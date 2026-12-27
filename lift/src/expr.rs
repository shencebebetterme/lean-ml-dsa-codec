//! Translate just the expression forms used by the selected statements.
//! Rust names are matched against this vocabulary, never spliced into Lean.
use quote::ToTokens;
use syn::{BinOp, Expr, Lit, Member};

pub type Result<T> = std::result::Result<T, String>;

pub fn tokens(t: &impl ToTokens) -> String {
    t.to_token_stream().to_string()
}

pub fn exact(t: &impl ToTokens, expected: impl ToTokens) -> Result<()> {
    let (got, want) = (tokens(t), tokens(&expected));
    if got == want {
        Ok(())
    } else {
        Err(format!("expected `{want}`, got `{got}`"))
    }
}

pub fn term(e: &Expr) -> Result<String> {
    let unsupported = || format!("unsupported codec expression `{}`", tokens(e));
    match e {
        Expr::Paren(p) => term(&p.expr),
        Expr::Path(p) => match tokens(p).as_str() {
            "x" | "j" | "vj" | "val" | "mask" | "xb" | "byte_step" | "b" | "z" => Ok(tokens(p)),
            "D :: USIZE" => Ok("d".into()),
            "P :: GAMMA1_MINUS_BETA" => Ok("bound".into()),
            _ => Err(unsupported()),
        },
        Expr::Field(f) if matches!(&f.member, Member::Unnamed(i) if i.index == 0) => {
            // Field elements are represented by their single u32 component.
            exact(&f.base, quote::quote!(vj))?;
            term(&f.base)
        }
        Expr::Lit(l) => match &l.lit {
            Lit::Int(n) => {
                let v = n.base10_parse::<u128>().map_err(|e| e.to_string())?;
                match n.suffix() {
                    "" | "u8" if v < 256 => Ok(v.to_string()),
                    "u128" => Ok(format!("BitVec.ofNat 128 {v}")),
                    _ => Err(unsupported()),
                }
            }
            _ => Err(unsupported()),
        },
        Expr::Binary(b) => {
            let op = match b.op {
                BinOp::Mul(_) => "*",
                BinOp::Sub(_) => "-",
                BinOp::BitAnd(_) => "&&&",
                BinOp::Shl(_) => "<<<",
                BinOp::Shr(_) => ">>>",
                BinOp::Ge(_) => "≥",
                BinOp::Eq(_) => "=",
                _ => return Err(unsupported()),
            };
            Ok(format!("({} {op} {})", term(&b.left)?, term(&b.right)?))
        }
        Expr::Call(c) => {
            let args: Vec<_> = c.args.iter().map(term).collect::<Result<_>>()?;
            match (tokens(&c.func).as_str(), args.as_slice()) {
                ("F :: Int :: one", []) => Ok("(BitVec.ofNat 32 1)".into()),
                ("F :: Int :: truncate", [x]) => Ok(format!("(BitVec.setWidth 32 {x})")),
                ("F :: small_reduce", [x]) => Ok(format!("(Field.smallReduce {x})")),
                ("u128 :: from_le_bytes", [x]) => Ok(format!("(Memory.fromLE {x})")),
                _ => Err(unsupported()),
            }
        }
        Expr::MethodCall(c) if c.turbofish.is_none() && c.args.is_empty() => {
            let receiver = term(&c.receiver)?;
            match c.method.to_string().as_str() {
                "into" => Ok(format!("(BitVec.setWidth 128 {receiver})")),
                "to_le_bytes" => Ok(format!("(Memory.toLE {receiver})")),
                "infinity_norm" => Ok(format!("(Field.maxNorm {receiver})")),
                _ => Err(unsupported()),
            }
        }
        Expr::Repeat(r) => Ok(format!(
            "(List.replicate {} {})",
            term(&r.len)?,
            term(&r.expr)?
        )),
        _ => Err(unsupported()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn translate(s: &str) -> Result<String> {
        term(&syn::parse_str(s).expect("valid Rust"))
    }

    #[test]
    fn preserves_order_and_precedence() {
        assert_eq!(translate("x >> (D::USIZE * j)").unwrap(), "(x >>> (d * j))");
        assert_eq!(translate("x - j - vj").unwrap(), "((x - j) - vj)");
        assert_ne!(translate("x << j"), translate("x >> j"));
        assert_eq!(
            translate("vj.0.into()").unwrap(),
            "(BitVec.setWidth 128 vj)"
        );
    }

    #[test]
    fn rejects_unknown_operations_and_bindings() {
        for expr in [
            "x / j",
            "x ^ mask",
            "x.wrapping_shl(j)",
            "vj.1",
            "other.0",
            "unsafe { x }",
            "f(x)",
            "x as u8",
            "P::NEW_BOUND",
            "z.infinity_norm(x)",
        ] {
            assert!(translate(expr).is_err(), "accepted {expr}");
        }
    }
}
