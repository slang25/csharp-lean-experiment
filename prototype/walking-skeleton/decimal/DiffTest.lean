import Std.Data.HashMap
import LeanVerify.Decimal
open LeanVerify

/-! Replays cases produced by `gen/` (real .NET results) against the Lean model; prints mismatches. -/

def u32 (i : Int) : Nat := (i % 4294967296).toNat

def decode (lo mid hi flags : Int) : Dec :=
  let f := u32 flags
  ⟨f ≥ 2147483648, u32 lo + u32 mid * 2^32 + u32 hi * 2^64, (f / 65536) % 256⟩

def toI32 (n : Nat) : Int := if n ≥ 2147483648 then (n : Int) - 4294967296 else n

def encode (d : Dec) : String :=
  let lo := d.mant % 2^32
  let mid := (d.mant / 2^32) % 2^32
  let hi := d.mant / 2^64
  let flags := d.scale * 65536 + (if d.neg then 2147483648 else 0)
  s!"{toI32 lo} {toI32 mid} {toI32 hi} {toI32 flags}"

def excName : DecError → String
  | .overflow => "EXC OverflowException"
  | .divideByZero => "EXC DivideByZeroException"

def res (r : Except DecError Dec) : String :=
  match r with | .ok d => encode d | .error e => excName e

def run (op : String) (a b : Dec) (extra : Int) : String :=
  match op with
  | "add" => res (Dec.add a b)
  | "sub" => res (Dec.sub a b)
  | "mul" => res (Dec.mul a b)
  | "div" => res (Dec.div a b)
  | "rem" => res (Dec.rem a b)
  | "cmp" => s!"INT {Dec.cmp a b}"
  | "round" => encode (Dec.round a (extra / 10).toNat (Dec.Rounding.ofCode (extra % 10).toNat))
  | "trunc" => encode (Dec.truncate a)
  | "floor" => encode (Dec.floor a)
  | "ceil" => encode (Dec.ceiling a)
  | "neg" => encode (Dec.negate a)
  | "abs" => encode (Dec.abs a)
  | "max" => encode (Dec.max a b)
  | "min" => encode (Dec.min a b)
  | "toi32" => match Dec.toIntTrunc a (-2147483648) 2147483647 with | .ok v => s!"INT {v}" | .error e => excName e
  | "toi64" => match Dec.toIntTrunc a (-9223372036854775808) 9223372036854775807 with | .ok v => s!"INT {v}" | .error e => excName e
  | "fromi32" | "fromi64" => encode (Dec.ofInt extra)
  | _ => "UNKNOWN OP"

def main (args : List String) : IO UInt32 := do
  let path := args.headD "cases.txt"
  let maxShow := (args.getD 1 "15").toNat!
  let lines ← IO.FS.lines path
  let mut fails : Std.HashMap String Nat := {}
  let mut total : Std.HashMap String Nat := {}
  let mut shown := 0
  for line in lines do
    match line.splitOn " -> " with
    | [lhs, expected] =>
      let p := (lhs.splitOn " ").toArray
      let op := p[0]!
      let n (i : Nat) : Int := p[i]!.toInt!
      let a := decode (n 1) (n 2) (n 3) (n 4)
      let b := decode (n 5) (n 6) (n 7) (n 8)
      let got := run op a b (n 9)
      total := total.insert op (total.getD op 0 + 1)
      -- Known .NET x86-64 bug (decimal research §5.1): `%` sometimes throws OverflowException although the
      -- remainder is representable. The model is the exact remainder; count these separately.
      if op == "rem" && expected == "EXC OverflowException" && !got.startsWith "EXC" then
        fails := fails.insert "rem-x64-bug" (fails.getD "rem-x64-bug" 0 + 1)
      else if got != expected then
        fails := fails.insert op (fails.getD op 0 + 1)
        if shown < maxShow then
          shown := shown + 1
          IO.println s!"MISMATCH {op}: a={repr a} b={repr b} extra={n 9}\n   .NET: {expected}\n   Lean: {got}"
    | _ => pure ()
  let mut bad := 0
  IO.println s!"rem cases where .NET (x86-64) threw OverflowException on a representable remainder: {fails.getD "rem-x64-bug" 0}"
  for (op, t) in total.toList do
    let f := fails.getD op 0
    bad := bad + f
    let f := if op == "rem" then f else f
    IO.println s!"{op}: {t - f}/{t} agree"
  return if bad = 0 then 0 else 1
