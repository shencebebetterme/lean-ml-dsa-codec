//! Bind the two windows(2) predicates, length and tail tests to a narrowly
//! checked implementation of Hint::bit_unpack.
use crate::expr::{Result, exact, tokens};
use crate::{branch, loop_body, only};
use quote::{ToTokens, quote};
use syn::{BinOp, Expr, File, ImplItem, Item};

fn disjunction(e: &Expr) -> Result<(&Expr, &Expr)> {
    if let Expr::Binary(b) = e
        && matches!(b.op, BinOp::Or(_))
    {
        return Ok((&b.left, &b.right));
    }
    Err("expected short-circuit disjunction".into())
}

fn comparison(e: &Expr, lhs: impl ToTokens, rhs: impl ToTokens) -> Result<&'static str> {
    let Expr::Binary(b) = e else {
        return Err("expected a hint comparison".into());
    };
    exact(&b.left, lhs)?;
    exact(&b.right, rhs)?;
    match b.op {
        BinOp::Lt(_) => Ok("<"),
        BinOp::Le(_) => Ok("≤"),
        BinOp::Gt(_) => Ok(">"),
        BinOp::Ge(_) => Ok("≥"),
        BinOp::Eq(_) => Ok("="),
        _ => Err(format!("unsupported hint predicate `{}`", tokens(e))),
    }
}

fn window(e: &Expr, xs: impl ToTokens) -> Result<&'static str> {
    if let Expr::Unary(test) = e
        && let Expr::MethodCall(all) = &*test.expr
        && let Some(Expr::Closure(f)) = all.args.first()
    {
        let cmp = &*f.body;
        // Reconstruct the entire context, including negation, capture,
        // iterator, closure binding and argument count.
        exact(e, quote!(!#xs.windows(2).all(|w| #cmp)))?;
        return comparison(cmp, quote!(w[0]), quote!(w[1]));
    }
    Err("expected negated windows predicate".into())
}

pub fn generate(file: &File) -> Result<String> {
    let methods = file.items.iter().filter_map(|item| match item {
        Item::Impl(i) if i.trait_.is_none() && exact(&i.self_ty, quote!(Hint<P>)).is_ok() => {
            Some(i.items.iter())
        }
        _ => None,
    });
    let body = only(
        methods.flatten().filter_map(|item| match item {
            ImplItem::Fn(f) if f.sig.ident == "bit_unpack" => Some(&f.block),
            _ => None,
        }),
        "Hint::bit_unpack",
    )?;
    let [
        split,
        cuts,
        indices,
        max,
        preflight,
        empty,
        start,
        outer,
        out,
    ] = body.stmts.as_slice()
    else {
        return Err("unexpected hint unpack wrapper".into());
    };
    exact(split, quote!(let (indices, cuts) = P::split_hint(y);))?;
    exact(
        cuts,
        quote!(let cuts: Array<usize, P::K> = cuts.iter().map(|x| usize::from(*x)).collect();),
    )?;
    exact(
        indices,
        quote!(let indices: Array<usize, P::Omega> = indices.iter().map(|x| usize::from(*x)).collect();),
    )?;
    exact(
        max,
        quote!(let max_cut: usize = cuts.iter().copied().max().expect("should have a maximum");),
    )?;
    let (condition, reject) = branch(preflight)?;
    exact(reject, quote!(return None;))?;
    let (left, tail) = disjunction(condition)?;
    let (order, bound) = disjunction(left)?;
    let cuts_op = window(order, quote!(cuts))?;
    let limit_op = comparison(bound, quote!(max_cut), quote!(indices.len()))?;
    let tail_op = comparison(
        tail,
        quote!(indices[max_cut..].iter().copied().max().unwrap_or(0)),
        quote!(0),
    )?;
    exact(empty, quote!(let mut h = Self::default();))?;
    exact(start, quote!(let mut start = 0;))?;
    let [slice, row, set, advance] =
        loop_body(outer, quote!((i, &end)), quote!(cuts.iter().enumerate()))?
    else {
        return Err("unexpected hint row".into());
    };
    exact(slice, quote!(let indices = &indices[start..end];))?;
    let (ordered, reject) = branch(row)?;
    exact(reject, quote!(return None;))?;
    let row_op = window(ordered, quote!(indices))?;
    let [write] = loop_body(set, quote!(&j), quote!(indices))? else {
        return Err("expected exactly one flag write".into());
    };
    let syn::Stmt::Expr(Expr::Assign(a), Some(_)) = write else {
        return Err("expected a flag assignment".into());
    };
    exact(&a.left, quote!(h.0[i][j]))?;
    let Expr::Lit(syn::ExprLit {
        lit: syn::Lit::Bool(value),
        ..
    }) = &*a.right
    else {
        return Err("expected a boolean flag".into());
    };
    let flag = value.value;
    exact(advance, quote!(start = end;))?;
    exact(out, quote!(Some(h)))?;
    Ok(format!(
        r#"namespace HintCode

def cutOK (a b : Nat) : Bool := decide (a {cuts_op} b)
def tooLong (maxCut len : Nat) : Bool := decide (maxCut {limit_op} len)
def nonzero (tailMax : Nat) : Bool := decide (tailMax {tail_op} 0)
def rowOK (a b : Nat) : Bool := decide (a {row_op} b)

def window (idx : Bytes) (start stop : Nat) := (idx.drop start).take (stop-start)
def write (row : Vector Bool 256) (j : Nat) := row.setIfInBounds j {flag}

end HintCode
"#
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_have_distinct_relations() {
        let cuts = syn::parse_quote!(!cuts.windows(2).all(|w| w[0] <= w[1]));
        let row = syn::parse_quote!(!indices.windows(2).all(|w| w[0] < w[1]));
        assert_eq!(window(&cuts, quote!(cuts)).unwrap(), "≤");
        assert_eq!(window(&row, quote!(indices)).unwrap(), "<");
        assert!(window(&row, quote!(cuts)).is_err());
        let flipped = syn::parse_quote!(!cuts.windows(2).all(|w| w[1] <= w[0]));
        assert!(window(&flipped, quote!(cuts)).is_err());
    }
}
