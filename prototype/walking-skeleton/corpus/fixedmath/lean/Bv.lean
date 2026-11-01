import Std.Tactic.BVDecide
-- The facts FastMul's "may wrap" obligations need, stated on bit-vectors (all inputs).
example (x : BitVec 64) : (x &&& 0xFFFFFFFF#64).msb = false := by bv_decide
example (x y : BitVec 64) : BitVec.umulOverflow (x &&& 0xFFFFFFFF#64) (y &&& 0xFFFFFFFF#64) = false := by bv_decide
