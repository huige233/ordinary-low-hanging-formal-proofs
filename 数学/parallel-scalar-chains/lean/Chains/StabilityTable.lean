import Std

namespace Chains.Stability

def atSeven (signed : Bool) : Nat → Nat
  | 1 => 12
  | 2 | 3 | 5 => 11
  | 4 | 6 | 7 | 10 | 11 | 13 | 19 | 21 => 10
  | 9 => if signed then 10 else 11
  | 17 => if signed then 9 else 11
  | 18 | 25 => if signed then 9 else 10
  | 8 | 12 | 14 | 15 | 20 | 22 | 23 | 26 | 27 | 29 => 9
  | 16 | 24 | 28 | 30 | 31 => 8
  | 32 => 7
  | 33 => if signed then 8 else 10
  | _ => 0

private def row (signed : Bool) : Nat → Nat
  | 0 => if signed then 0x7677878887889898878898999899a9aab0 else 0x9677878897889899a7889899a899a9aab0
  | 1 => 0x9aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0
  | 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaa900
  | 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaa9000
  | 4 => 0xa999a999a999a9aaa9aaa9aaa80000
  | 5 => 0xaaaaaaaaaaaaaaaaaaaaaaa900000
  | 6 => 0x9a99a9aa99a9aaa9aaaaa8000000
  | 7 => 0xaa99a9aaaa9a9aaaaaa80000000
  | 8 => if signed then 0x989898999899a9aaa700000000 else 0x98989899a899a9aaa700000000
  | 9 => if signed then 0x9aaaaa9a9aaaaaa8000000000 else 0xaaaaaaaaaaaaaaa9000000000
  | 10 => 0xaa99aaa9aaaaa80000000000
  | 11 => 0x9aaaaa9aaaa800000000000
  | 12 => 0x99999899a7000000000000
  | 13 => 0xaaaa9aa80000000000000
  | 14 => if signed then 0x99989700000000000000 else 0x9aa89700000000000000
  | 15 => if signed then 0x9987000000000000000 else 0xaa87000000000000000
  | 16 => if signed then 0x860000000000000000 else 0xa60000000000000000
  | _ => 0

def pairCredit (signed : Bool) (left right : Nat) : Nat :=
  let digits := if left = right then
    (if signed then 0x65667677767787877677878887889899a0 else 0x75667677767787888677878897889899a0)
    else row signed left
  (digits >>> (4*right)) % 16

def gatesNeeded (left right : Nat) := if left = right then 1 else 2

end Chains.Stability
