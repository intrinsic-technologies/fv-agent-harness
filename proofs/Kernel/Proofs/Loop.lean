import Kernel.Proofs.DirectRegs
import Kernel.Proofs.TableFrameStore

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem Cert.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → Cert cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    Cert (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem Cert.atPc {n} {x : View} {pc : Addr} {Q : View → Prop} (eq : x.pc = pc)
    (p : Cert n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : Cert n x Q := by
  rw [← eq] at p
  exact p

abbrev Regs := Vector Addr 32

def KeepsRegs (changes : List Nat) (rs ss : Regs) :=
  ∀ j : Nat, ∀ h : j < 32, j ∉ changes → ss[j] = rs[j]

theorem KeepsRegs.refl (rs : Regs) (changes : List Nat) : KeepsRegs changes rs rs :=
  fun _ _ _ => rfl

theorem KeepsRegs.trans {changes : List Nat} {rs ss ts : Regs}
    (a : KeepsRegs changes rs ss) (b : KeepsRegs changes ss ts) : KeepsRegs changes rs ts :=
  fun j hj keep => (b j hj keep).trans (a j hj keep)

theorem KeepsRegs.mono {c d : List Nat} {rs ss : Regs}
    (a : KeepsRegs c rs ss) (h : ∀ i ∈ c, i ∈ d) : KeepsRegs d rs ss :=
  fun j hj keep => a j hj fun m => keep (h _ m)

def bump (i : Nat) := BitVec.ofNat 64 i

theorem bump_add (i j : Nat) : bump i + bump j = bump (i+j) :=
  (BitVec.ofNat_add i j).symm

theorem bump_next (i : Nat) : bump i + 1#64 = bump (i+1) := bump_add _ _

theorem scaled (i : Nat) : bump i <<< 3 = BitVec.ofNat 64 (8*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 i * BitVec.ofNat 64 8 = _
  rw [← BitVec.ofNat_mul,Nat.mul_comm]

theorem neq_branch {width : Nat} (x y : BitVec width) :
    condHolds 5 (cmpSpec x y) = !(x == y) := by
  change (!(x - y == 0)) = _
  by_cases h : x = y
  · simp [h]
  · have ne : x-y ≠ 0 := fun eq => h (by simpa using BitVec.sub_eq_iff_eq_add.mp eq)
    rw [show (x-y == 0) = false by exact beq_eq_false_iff_ne.mpr ne,
      show (x == y) = false by exact beq_eq_false_iff_ne.mpr h]

theorem bump_branch {limit : Nat} (i : Nat) (hi : i ≤ limit) (hl : limit < 2^64)
    (back exit : Addr) :
    (if condHolds 5 (cmpSpec (bump i) (bump limit)) then back else exit) =
      if i = limit then exit else back := by
  have equal : bump i = bump limit ↔ i = limit := by
    rw [bump,bump,addr_eq,addr_nat (by omega),addr_nat hl]
  rw [neq_branch]
  by_cases he : i = limit
  · simp [he]
  · simp [mt equal.mp he,he]

theorem Inside.sub {P} {a : Addr} {len : Nat} (h : Inside P a len) (off n : Nat)
    (fit : off+n ≤ len) : Inside P (a + BitVec.ofNat 64 off) n := by
  obtain ⟨hi,lo,range⟩ := h
  exact Inside.plus (by omega) lo fun p hp hq => range p (by omega) (by omega)

theorem WordAt.read {m : Ram} {a x : Addr} (h : WordAt m a x) : memLoad m a 64 = x :=
  BusMemory.ValueAt.ram h rfl

theorem WordAt.write (m : Ram) (a x : Addr) : WordAt (memStore m a x) a x :=
  memStore_getElem?_self_of_le m a x (by decide)

theorem WordAt.past {m : Ram} {a x : Addr} (h : WordAt m a x) (b v : Addr)
    (apart : Separate b 8 a 8) : WordAt (memStore m b v) a x := by
  obtain ⟨hb,ha,apart⟩ := apart
  intro i hi
  rw [← h i hi]
  apply memStore_getElem?_of_ne
  intro j hj eq
  have he := congrArg BitVec.toNat eq
  change j < 8 at hj
  rw [addr_sum _ _ (by omega),addr_sum _ _ (by omega)] at he
  omega

end Kernel.Proofs.Direct
