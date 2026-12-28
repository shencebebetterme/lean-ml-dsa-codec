//! Parse three files from two pinned RustCrypto releases. Translate the expressions that act
//! on one block, the hint windows and the signature rejection guard. Validate the surrounding
//! loop shapes separately. See docs/correspondence.md for the trust boundary.
mod expr;
mod hint;

use expr::{Result, exact, term};
use quote::quote;
use std::{env, fs, process::ExitCode};
use syn::{BinOp, Block, Expr, ExprForLoop, ExprIf, File, ImplItem, Item, Stmt};

fn only<T>(mut xs: impl Iterator<Item = T>, name: &str) -> Result<T> {
    let x = xs.next().ok_or_else(|| format!("missing {name}"))?;
    if xs.next().is_some() {
        return Err(format!("ambiguous {name}"));
    }
    Ok(x)
}

fn function<'a>(file: &'a File, name: &str) -> Result<&'a Block> {
    let blocks = file.items.iter().filter_map(|item| match item {
        Item::Fn(f) if f.sig.ident == name => Some(f.block.as_ref()),
        _ => None,
    });
    only(blocks, name)
}

fn signature_decode(file: &File) -> Result<&Block> {
    let methods = file.items.iter().filter_map(|item| match item {
        Item::Impl(i) if i.trait_.is_none() && exact(&i.self_ty, quote!(Signature<P>)).is_ok() => {
            Some(i.items.iter())
        }
        _ => None,
    });
    only(
        methods.flatten().filter_map(|item| match item {
            ImplItem::Fn(f) if f.sig.ident == "decode" => Some(&f.block),
            _ => None,
        }),
        "Signature::decode",
    )
}

fn init(s: &Stmt, binding: impl quote::ToTokens) -> Result<&Expr> {
    let Stmt::Local(l) = s else {
        return Err("expected a local binding".into());
    };
    exact(&l.pat, binding)?;
    let value = l.init.as_ref().ok_or("missing initializer")?;
    if value.diverge.is_some() || !l.attrs.is_empty() {
        return Err("unexpected local control flow or attribute".into());
    }
    Ok(&value.expr)
}

fn loop_body(s: &Stmt, pat: impl quote::ToTokens, iter: impl quote::ToTokens) -> Result<&[Stmt]> {
    let Stmt::Expr(
        Expr::ForLoop(ExprForLoop {
            pat: p,
            expr,
            body,
            label: None,
            ..
        }),
        None,
    ) = s
    else {
        return Err("expected a for loop".into());
    };
    exact(p, pat)?;
    exact(expr, iter)?;
    Ok(&body.stmts)
}

fn branch(s: &Stmt) -> Result<(&Expr, &Stmt)> {
    let Stmt::Expr(
        Expr::If(ExprIf {
            cond,
            then_branch,
            else_branch: None,
            ..
        }),
        None,
    ) = s
    else {
        return Err("expected an if without else".into());
    };
    let [action] = then_branch.stmts.as_slice() else {
        return Err("expected a single conditional action".into());
    };
    Ok((cond, action))
}

fn assign(s: &Stmt) -> Result<String> {
    let Stmt::Expr(Expr::Assign(a), Some(_)) = s else {
        return Err("expected an assignment to vj.0".into());
    };
    exact(&a.left, quote!(vj.0))?;
    term(&a.right)
}

fn encode(block: &Block) -> Result<String> {
    let [v_step, b_step, bytes, vc, bc, outer, result] = block.stmts.as_slice() else {
        return Err("unexpected byte_encode wrapper".into());
    };
    exact(v_step, quote!(let val_step = D::ValueStep::USIZE;))?;
    exact(b_step, quote!(let byte_step = D::ByteStep::USIZE;))?;
    exact(
        bytes,
        quote!(let mut bytes = EncodedPolynomial::<D>::default();),
    )?;
    exact(vc, quote!(let vc = vals.chunks(val_step);))?;
    exact(bc, quote!(let bc = bytes.chunks_mut(byte_step);))?;
    exact(result, quote!(bytes))?;
    let [zero, inner, xb, copy] = loop_body(outer, quote!((v, b)), quote!(vc.zip(bc)))? else {
        return Err("unexpected encoding block".into());
    };
    let [widen, update] = loop_body(inner, quote!((j, vj)), quote!(v.iter().enumerate()))? else {
        return Err("unexpected encoding iteration".into());
    };
    let Stmt::Expr(Expr::Binary(b), Some(_)) = update else {
        return Err("expected a compound accumulator update".into());
    };
    if !matches!(b.op, BinOp::BitOrAssign(_)) {
        return Err("expected a bitwise OR assignment".into());
    }
    exact(&b.left, quote!(x))?;
    exact(copy, quote!(b.copy_from_slice(&xb[..byte_step]);))?;
    let start = term(init(zero, quote!(mut x))?)?;
    let widen = term(init(widen, quote!(vj: u128))?)?;
    let insert = term(&b.right)?;
    let store = term(init(xb, quote!(xb))?)?;
    Ok(format!(
        r#"def start : U128 := {start}

def packStep (d j : Nat) (x : U128) (vj : U32) : U128 :=
  let vj := {widen}
  x ||| {insert}

def writeBlock (x : U128) (byte_step : Nat) : Bytes :=
  let xb := {store}
  xb.take byte_step
"#
    ))
}

fn decode(block: &Block) -> Result<String> {
    let [v_step, b_step, mask, vals, vc, bc, outer, result] = block.stmts.as_slice() else {
        return Err("unexpected byte_decode wrapper".into());
    };
    exact(v_step, quote!(let val_step = D::ValueStep::USIZE;))?;
    exact(b_step, quote!(let byte_step = D::ByteStep::USIZE;))?;
    exact(vals, quote!(let mut vals = DecodedValue::default();))?;
    exact(vc, quote!(let vc = vals.chunks_mut(val_step);))?;
    exact(bc, quote!(let bc = bytes.chunks(byte_step);))?;
    exact(result, quote!(vals))?;
    let [zero, copy, x, inner] = loop_body(outer, quote!((v, b)), quote!(vc.zip(bc)))? else {
        return Err("unexpected decoding block".into());
    };
    exact(copy, quote!(xb[..byte_step].copy_from_slice(b);))?;
    let [val, store, special] =
        loop_body(inner, quote!((j, vj)), quote!(v.iter_mut().enumerate()))?
    else {
        return Err("unexpected decoding iteration".into());
    };
    let (guard, body) = branch(special)?;
    let mask = term(init(mask, quote!(mask))?)?;
    let start = term(init(zero, quote!(mut xb))?)?;
    let read = term(init(x, quote!(x))?)?;
    let narrow = term(init(val, quote!(val))?)?;
    let store = assign(store)?;
    let test = term(guard)?;
    let reduce = assign(body)?;
    Ok(format!(
        r#"def mask (d : Nat) : U32 := {mask}

def readBlock (b : Bytes) (byte_step : Nat) : U128 :=
  let xb : Bytes := {start}
  let xb := Memory.copyPrefix xb byte_step b
  let x := {read}
  x

def unpackStep (d j : Nat) (x : U128) (mask : U32) : U32 :=
  let val := {narrow}
  let vj := {store}
  if {test} then {reduce} else vj
"#
    ))
}

fn norm_guard(block: &Block) -> Result<String> {
    let [split, clone, z, hint, guard, out] = block.stmts.as_slice() else {
        return Err("unexpected Signature::decode wrapper".into());
    };
    exact(split, quote!(let (c_tilde, z, h) = P::split_sig(enc);))?;
    exact(clone, quote!(let c_tilde = c_tilde.clone();))?;
    exact(z, quote!(let z = MaybeBox::new(P::decode_z(z));))?;
    exact(hint, quote!(let h = Hint::bit_unpack(h)?;))?;
    exact(out, quote!(Some(Self { c_tilde, z, h })))?;
    let (test, err) = branch(guard)?;
    exact(err, quote!(return None;))?;
    let cond = term(test)?;
    Ok(format!(
        "def rejectNorm (z : List Nat) (bound : Nat) : Bool := decide {cond}\n"
    ))
}

fn generate(encoding: &File, signatures: &File, hints: &File) -> Result<String> {
    let enc = encode(function(encoding, "byte_encode")?)?;
    let dec = decode(function(encoding, "byte_decode")?)?;
    let hint = hint::generate(hints)?;
    let guard = norm_guard(signature_decode(signatures)?)?;
    Ok(format!(
        r#"import MlDsa.Source.Memory
import MlDsa.Scalar

/-!
Generated by scripts/lift.py from RustCrypto module-lattice 0.2.6 and ml-dsa 0.1.3.
See third_party/ for both MIT notices. Loop composition and byte operations are
modeled separately. The d = 12 branch is unreachable for ML-DSA.
-/
namespace MlDsa.Source
open Word Field

{enc}
{dec}
{guard}
{hint}
end MlDsa.Source
"#
    ))
}

fn run() -> Result<String> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [encoding, signatures, hints] = args.as_slice() else {
        return Err("usage: mldsa-codec-lift encoding.rs lib.rs hint.rs".into());
    };
    let parse = |path: &str| -> Result<File> {
        let contents = fs::read_to_string(path).map_err(|e| e.to_string())?;
        syn::parse_file(&contents).map_err(|e| e.to_string())
    };
    generate(&parse(encoding)?, &parse(signatures)?, &parse(hints)?)
}

fn main() -> ExitCode {
    match run() {
        Ok(s) => {
            print!("{s}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("lift failed: {e}");
            ExitCode::FAILURE
        }
    }
}
