#!/usr/bin/env python3
"""Reproduce compact fixtures or stream every case from a pinned ACVP snapshot."""

import argparse
import hashlib
import json
import sys
import time
from http.client import IncompleteRead
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import urlopen

REV = "3adf0837732eab0f801b387692b2db2166687208"
ROOT = f"https://raw.githubusercontent.com/usnistgov/ACVP-Server/{REV}/gen-val/json-files"
SHA256 = {
    ("keyGen", "prompt"): "e452891e6849605ece0dedaf0d4cd216cda283abd950d7503921e7b46a3f7953",
    ("keyGen", "expectedResults"): "2de20e48f07d0e3895b84197917f564504670f17c368a36eae1eed4bc20dbf85",
    ("sigGen", "prompt"): "ac916a58f4db15d30684686deaec4426b8d713932f0389ff2728e93abd7f62d6",
    ("sigGen", "expectedResults"): "17bf0355c6e30c58bf2947d01c1018c0290cb675faf1801a480ab2887e435261",
}


def download(url):
    """Retry only transient transport failures. Never retry an integrity error."""
    for attempt in range(5):
        try:
            with urlopen(url, timeout=45) as response:
                return response.read()
        except (URLError, TimeoutError, ConnectionError, IncompleteRead) as exc:
            if isinstance(exc, HTTPError) and exc.code not in (408, 429, 500, 502, 503, 504):
                raise
            if attempt == 4:
                raise
            delay = 2**attempt
            print(f"ACVP download failed ({exc}). Retrying in {delay}s.", file=sys.stderr)
            time.sleep(delay)


def read(cache, mode, role):
    folder = f"ML-DSA-{mode}-FIPS204"
    path = cache / f"{folder}.{role}.json"
    if path.is_file():
        data = path.read_bytes()
    else:
        data = download(f"{ROOT}/{folder}/{role}.json")
    if hashlib.sha256(data).hexdigest() != SHA256[mode, role]:
        raise ValueError(f"SHA-256 mismatch for {path}")
    if not path.is_file():
        cache.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    return json.loads(data)["testGroups"]


def records(args, mode):
    prompts = read(args.cache, mode, "prompt")
    results = read(args.cache, mode, "expectedResults")
    seen = set()
    for group, answer in zip(prompts, results, strict=True):
        if group["tgId"] != answer["tgId"]:
            raise ValueError("group identifier mismatch")
        level = group["parameterSet"].split("-")[-1]
        for test, result in zip(group["tests"], answer["tests"], strict=True):
            tc = test["tcId"]
            if tc != result["tcId"]:
                raise ValueError("test identifier mismatch")
            if not args.all and level in seen:
                continue
            seen.add(level)
            if mode == "keyGen":
                print("keys", level, tc, test["seed"], result["pk"], result["sk"])
            else:
                print("signature", level, tc, result["signature"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="all 75 key pairs and 360 signatures")
    parser.add_argument("--cache", type=Path, default=Path(".build/acvp"))
    arguments = parser.parse_args()
    for algorithm in ("keyGen", "sigGen"):
        records(arguments, algorithm)
