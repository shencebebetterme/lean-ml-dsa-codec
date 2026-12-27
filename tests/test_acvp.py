"""Exercise the ACVP transport without using the network or sleeping."""

import io
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from unittest.mock import call, patch
from urllib.error import HTTPError

from scripts import acvp


def failure(code):
    return HTTPError("https://example.invalid", code, "fixture", {}, None)


class DownloadTests(unittest.TestCase):
    def test_transient_error_then_success(self):
        errors = io.StringIO()
        events = [failure(503), TimeoutError(), io.BytesIO(b"ok")]
        with patch.object(acvp, "urlopen", side_effect=events), redirect_stderr(errors):
            with patch.object(acvp.time, "sleep") as wait:
                self.assertEqual(acvp.download("fixture"), b"ok")
                self.assertEqual(wait.call_args_list, [call(1), call(2)])
        self.assertIn("503", errors.getvalue())

    def test_failure_is_bounded(self):
        with patch.object(acvp, "urlopen", side_effect=failure(503)) as get:
            with patch.object(acvp.time, "sleep"), redirect_stderr(io.StringIO()):
                with self.assertRaises(HTTPError):
                    acvp.download("fixture")
            self.assertEqual(get.call_count, 5)

    def test_missing_input_is_not_retried(self):
        with patch.object(acvp, "urlopen", side_effect=failure(404)) as get:
            with self.assertRaises(HTTPError):
                acvp.download("fixture")
            self.assertEqual(get.call_count, 1)

    def test_bad_digest_never_reaches_cache(self):
        with tempfile.TemporaryDirectory() as td:
            with patch.object(acvp, "urlopen", return_value=io.BytesIO(b"corrupted")) as get:
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    acvp.read(Path(td), "keyGen", "prompt")
                self.assertEqual(get.call_count, 1)
            self.assertEqual(list(Path(td).iterdir()), [])
