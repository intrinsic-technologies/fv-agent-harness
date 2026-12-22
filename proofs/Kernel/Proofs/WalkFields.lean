import Kernel.Proofs.BusRead

namespace Kernel.Proofs.Direct.Walk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def index (v : Addr) (off : Nat) : BitVec 9 := v.extractLsb' off 9

def slot (root : Addr) (ix : BitVec 9) : Addr :=
  Runtime.concatBits (leftSize := 12) (rightSize := 52) 0
    (Runtime.concatBits (leftSize := 40) (rightSize := 12) (root.extractLsb' 12 40)
      (Runtime.concatBits (leftSize := 9) (rightSize := 3) ix 0))

def target (leaf v : Addr) : Addr :=
  Runtime.concatBits (leftSize := 52) (rightSize := 12)
    (Runtime.concatBits (leftSize := 12) (rightSize := 40) 0 (leaf.extractLsb' 12 40))
    (v.extractLsb' 0 12)

def control (x : Addr) := x.toNat < 2^46 ∧ x.toNat % 4096 = 0x23
def clean (x : Addr) := x.toNat < 2^46 ∧ x.toNat % 4096 = 0x63

structure Path (m : Ram) (cr3 v p : Addr) : Prop where
  root : cr3.toNat % 4096 = 0
  levels : ∃ a b c d,
    WordAt m (slot cr3 (index v 39)) a ∧ control a ∧
    WordAt m (slot a (index v 30)) b ∧ control b ∧
    WordAt m (slot b (index v 21)) c ∧ control c ∧
    WordAt m (slot c (index v 12)) d ∧ clean d ∧
    target d v = p ∧
    (slot cr3 (index v 39)).toNat + 8 ≤ statusPort.toNat ∧
    (slot a (index v 30)).toNat + 8 ≤ statusPort.toNat ∧
    (slot b (index v 21)).toNat + 8 ≤ statusPort.toNat ∧
    (slot c (index v 12)).toNat + 8 ≤ statusPort.toNat

theorem index_nat (v : Addr) (off : Nat) :
    (index v off).toNat = (v.toNat / 2^off) % 512 := by
  simp [index,BitVec.extractLsb',Nat.shiftRight_eq_div_pow]

theorem slot_eq (x : Addr) (ix : BitVec 9) (hx : x.toNat < 2^52) :
    slot x ix = BitVec.ofNat 64 (4096*(x.toNat/4096)+8*ix.toNat) := by
  have hi : ix.toNat < 512 := ix.isLt
  have hm : (x.extractLsb' 12 40).toNat = x.toNat / 4096 := by
    rw [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
  change BitVec.ofNat 64 (0 + (BitVec.ofNat 52 (((x.extractLsb' 12 40).toNat <<< 12) +
    (BitVec.ofNat 12 ((ix.toNat <<< 3)+0)).toNat)).toNat) = _
  simp only [BitVec.toNat_ofNat,hm,Nat.shiftLeft_eq,Nat.zero_add,Nat.add_zero]
  congr 1
  omega

theorem target_eq (x v : Addr) (hx : x.toNat < 2^52) :
    target x v = BitVec.ofNat 64 (4096*(x.toNat/4096)+v.toNat%4096) := by
  have hm : (x.extractLsb' 12 40).toNat = x.toNat / 4096 := by
    rw [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
  change BitVec.ofNat 64 (((BitVec.ofNat 52 (0+(x.extractLsb' 12 40).toNat)).toNat <<< 12)
      + (v.extractLsb' 0 12).toNat) = _
  rw [hm,Nat.zero_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.shiftLeft_eq]
  rw [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  congr 1
  omega

theorem control_of_page {p : Addr} (aligned : p.toNat % 4096 = 0) (below : p.toNat < 2^46) :
    control (p ||| 0x23#64) ∧ (p ||| 0x23#64).toNat = p.toNat + 0x23 := by
  have hz : p.extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',aligned]
  have eq : p ||| 0x23#64 = p + 0x23#64 := by bv_kernel
  unfold control
  rw [eq,show p + 0x23#64 = p + BitVec.ofNat 64 0x23 from rfl,addr_sum _ _ (by omega)]
  omega

theorem clean_of_page {p : Addr} (aligned : p.toNat % 4096 = 0) (below : p.toNat < 2^46) :
    clean (p ||| 0x63#64) ∧ (p ||| 0x63#64).toNat = p.toNat + 0x63 := by
  have hz : p.extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',aligned]
  have eq : p ||| 0x63#64 = p + 0x63#64 := by bv_kernel
  unfold clean
  rw [eq,show p + 0x63#64 = p + BitVec.ofNat 64 0x63 from rfl,addr_sum _ _ (by omega)]
  omega

structure Fields (x : Addr) (lo : BitVec 8) : Prop where
  p : x.extractLsb' 0 1 = 1
  rw : x.extractLsb' 1 1 = 1
  us : x.extractLsb' 2 1 = 0
  pwt : x.extractLsb' 3 1 = 0
  pcd : x.extractLsb' 4 1 = 0
  a : x.extractLsb' 5 1 = 1
  ps : x.extractLsb' 7 1 = 0
  restart : x.extractLsb' 11 1 = 0
  xd : x.extractLsb' 63 1 = 0
  low : x.extractLsb' 0 8 = lo

theorem control.fields {x : Addr} (h : control x) : Fields x 0x23 := by
  have hlo : x.extractLsb' 0 12 = 35#12 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',h.2]
  have hhi : x.extractLsb' 46 18 = 0#18 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h.1]
  constructor <;> bv_kernel

theorem clean.fields {x : Addr} (h : clean x) : Fields x 0x63 := by
  have hlo : x.extractLsb' 0 12 = 99#12 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',h.2]
  have hhi : x.extractLsb' 46 18 = 0#18 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h.1]
  constructor <;> bv_kernel

end Kernel.Proofs.Direct.Walk
