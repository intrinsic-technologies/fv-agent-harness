import Kernel.Proofs.SysTransitionTokenTotal
import Kernel.Proofs.ProcessClockAccess

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {m : Ram} {x z : View} {dst : Addr} {data : ByteArray}

def Mapped (m : Ram) (dst : Addr) : Prop :=
  ∀ j < 1024, ∃ p, userByteAddress m 0 (dst.toNat+j) true p

theorem Mapped.frame {r : Ram} (mapped : Mapped m dst) (tree : UserState.Tree m 0)
    (fr : Frame (c6iMetalLayout.slotTables 0).contains m r) : Mapped r dst := by
  intro j lt
  obtain ⟨p,addr⟩ := mapped j lt
  have walk : walkUserVa r (c6iMetalLayout.slotPml4 0) (dst.toNat+j) =
      walkUserVa m (c6iMetalLayout.slotPml4 0) (dst.toNat+j) :=
    tree.holds.walk_frame fr _ _ _ _
  refine ⟨p,?_⟩
  unfold userByteAddress
  rw [walk]
  exact addr

theorem Mapped.access (mapped : Mapped x.ram x.regs[6]) (tree : UserState.Tree x.ram 0)
    (ne : size x.ram ≠ 0) (fit : (size x.ram).toNat ≤ 1024) : Token.access x = 0 := by
  have pos : 0 < (size x.ram).toNat := Nat.pos_of_ne_zero fun zero =>
    ne (BitVec.eq_of_toNat_eq zero)
  obtain ⟨bound,ok⟩ := ProcessClock.allowedOfBytes (va := x.regs[6]) tree pos
    (fun j lt => ⟨true,mapped j (Nat.lt_of_lt_of_le lt fit)⟩) true
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at ok
  rw [Token.access,Direct.UserCopy.Access.result,ite_eq_right ne,
    ite_eq_right (Nat.not_le.mpr bound),Direct.UserCopy.Leaf.result_eq _ _ _
      (Direct.UserCopy.Access.nonempty ne bound),ite_eq_left ok]

theorem count (hw : valid w) (key : Direct.FsRun.Protected w m) :
    (size m).toNat = (w.payload 3).size := by
  obtain ⟨len,limit,_⟩ := key_length hw
  change (KernelObjects.Ramfs.inoSize m 2).toNat = _
  rw [key.key_size,bump,addr_nat (by omega),len]

/-- A mapped destination succeeds exactly for a nonempty token of at most 1024 bytes.
The other file sizes return without any memory change. -/
theorem Outcome.mapped (h : Outcome x z) (hw : valid w) (key : Direct.FsRun.Protected w x.ram)
    (tree : UserState.Tree x.ram 0) (mapped : Mapped x.ram x.regs[6]) :
    ((1 ≤ z.regs[0].toNat ∧ z.regs[0].toNat ≤ 1024) ↔
      (1 ≤ (w.payload 3).size ∧ (w.payload 3).size ≤ 1024)) ∧
    ((1 ≤ (w.payload 3).size ∧ (w.payload 3).size ≤ 1024) →
      z.regs[0].toNat = (w.payload 3).size ∧ Complete x z ∧ access x = 0) ∧
    (¬ (1 ≤ (w.payload 3).size ∧ (w.payload 3).size ≤ 1024) → z.ram = x.ram) := by
  have len := count hw key
  have id : inode x.ram = 3 := key.key_id
  by_cases validLen : 1 ≤ (w.payload 3).size ∧ (w.payload 3).size ≤ 1024
  · have ne : size x.ram ≠ 0 := by
      intro zero
      rw [zero] at len
      change 0 = _ at len
      omega
    have fit : (size x.ram).toNat ≤ 1024 := by omega
    have lh := (key_length hw).1
    have used : 0 < Direct.FsRun.keyPages w := by unfold Direct.FsRun.keyPages; omega
    have blk : block x.ram = 1 := (key.key_blk 0 (by decide)).trans (ite_eq_left used)
    have good := mapped.access tree ne fit
    have complete := h.copied ⟨id,ne,fit,blk⟩
    have returned : z.regs[0].toNat = (w.payload 3).size := by
      rw [complete.value,answer,ite_eq_left good,len]
    exact ⟨by rw [returned],fun _ => ⟨returned,complete,good⟩,fun bad => (bad validLen).elim⟩
  have bad : ¬ Valid x.ram := by
    rintro ⟨_,ne,fit,_⟩
    have pos : 0 < (size x.ram).toNat := Nat.pos_of_ne_zero fun zero =>
      ne (BitVec.eq_of_toNat_eq zero)
    omega
  refine ⟨⟨?_,fun ok => (validLen ok).elim⟩,fun ok => (validLen ok).elim,fun _ => h.rejected bad⟩
  rw [h.value,Token.value,ite_eq_left id]
  by_cases empty : size x.ram = 0
  · rw [ite_eq_left empty]
    exact fun bounds => absurd bounds.2 (by decide)
  have pos : 0 < (size x.ram).toNat := Nat.pos_of_ne_zero fun zero =>
    empty (BitVec.eq_of_toNat_eq zero)
  rw [ite_eq_right empty,ite_eq_left (by omega : 1024 < (size x.ram).toNat)]
  exact fun bounds => absurd bounds.2 (by decide)

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
