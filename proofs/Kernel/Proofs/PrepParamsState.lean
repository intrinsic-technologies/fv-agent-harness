import Kernel.Proofs.PrepParamsLength
import Kernel.Proofs.PrepParamsCompare

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Held (l : Loader) (x : View) (m : Ram) : Prop where
  bank : Bank m
  code : Immutable m
  writes : Writes 0x123fef0 x.ram m
  saved : Saved m l.cmd x.regs[12] (bump l.command.size) x.regs[15]

structure Active (l : Loader) (x y : View) : Prop where
  held : Held l x y.ram
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123fee0
  dst : y.regs[3] = 0x123fef8
  other : y.regs[13] = x.regs[13]

structure Cursor (l : Loader) (x : View) (pc a : Addr) (xs : List UInt8) (y : View) : Prop where
  ip : y.pc = pc
  active : Active l x y
  src : y.regs[14] = a
  len : y.regs[15] = bump xs.length
  bytes : Bytes y.ram a xs
  small : xs.length < 256
  long : 69 ≤ xs.length

structure SeedInput (l : Loader) (e : PlatformEnv) (x y : View) : Prop where
  cmd : ∃ a, Cursor l x 0x20afd0 a (seedCmdToken e).data.toList y
  epoch : y.regs[12] = e.bootEpochSec.toBitVec

variable {m r : Ram} {x y z : View} {l : Loader} {pc a ret : Addr} {xs : List UInt8}
variable {matched : Bool} {i j : Nat}

theorem Held.update (s : Held l x m) (h : Writes 0x123fec0 m r) : Held l x r :=
  ⟨h.backed s.bank,h.code s.code,s.writes.trans (h.mono (by decide)),s.saved.after h⟩

theorem Active.compared (s : Active l x y) (c : Compared ret matched y z) :
    Active l x z :=
  ⟨s.held.update c.writes,c.sp,c.bp,
    (c.keep 3 (by decide) (by decide)).trans s.dst,
    (c.keep 13 (by decide) (by decide)).trans s.other⟩

theorem Cursor.compared (s : Cursor l x pc a xs y) (c : Compared ret matched y z) :
    Cursor l x ret a xs z :=
  ⟨c.pc,s.active.compared c,(c.keep 14 (by decide) (by decide)).trans s.src,
    (c.keep 15 (by decide) (by decide)).trans s.len,(c.writes.mono (by decide)).bytes s.bytes,
    s.small,s.long⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem n32 (hi : i < 256) : ((bump i).setWidth 32).toNat = i := by
  rw [BitVec.toNat_setWidth,bump,addr_nat (by omega),Nat.mod_eq_of_lt (by omega)]

omit [Kernel.Proofs.NetworkConfig] in
theorem wide32 (hi : i < 256) : ((bump i).setWidth 32).setWidth 64 = bump i := by
  apply BitVec.setWidth_setWidth_eq_self
  change (bump i).toNat < 2^32
  rw [bump,addr_nat (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem short_ne (hi : i < 256) (hj : j ≤ 256) (ne : i ≠ j) :
    (bump i).setWidth 32 ≠ BitVec.ofNat 32 j := by
  intro eq
  have n := congrArg BitVec.toNat eq
  rw [n32 hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at n
  exact ne n

omit [Kernel.Proofs.NetworkConfig] in
theorem short_jb (hi : i < 256) (hj : j ≤ i) :
    condHolds 2#4 (cmpSpec ((bump i).setWidth 32) (BitVec.ofNat 32 j)) = false := by
  refine (cmp_jb _ _).trans ?_
  rw [n32 hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_false (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem short_jae (hi : i < 256) (hj : j ≤ i) :
    condHolds 3#4 (cmpSpec ((bump i).setWidth 32) (BitVec.ofNat 32 j)) = true := by
  refine (cmp_jae _ _).trans ?_
  rw [n32 hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_true hj

omit [Kernel.Proofs.NetworkConfig] in
theorem drop_width (hi : i < 256) (hj : j ≤ i) :
    (((bump i).setWidth 32 + BitVec.ofNat 32 (2^32-j)).setWidth 64) = bump (i-j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,n32 hi,BitVec.toNat_ofNat,bump,addr_nat (by omega)]
  omega

end Kernel.Proofs.Direct.PrepParams
