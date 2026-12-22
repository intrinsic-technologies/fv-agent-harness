import Kernel.Proofs.ProcessSwitchTokenSpec
import Kernel.Proofs.ProcessSwitchFrame

namespace Kernel.Proofs.Direct.ProcessSwitch.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Elf
open RunGuardCold.Fresh (FreshKeep)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- User-visible consequences of a read from the token inode. A successful
read can change only the prefix that the kernel actually copied. -/
def Result (w : InitialWorld) (x y : PlatformState) : Prop :=
  let file := w.payload 3
  let dst := (regRdi x.cpu).toNat
  let n := (regRax y.cpu).toNat
  ProcessView.Frame 0 x y (ProcessView.Buffer x 0 dst 1024) ∧
  ((1 ≤ n ∧ n ≤ 1024) ↔ (1 ≤ file.size ∧ file.size ≤ 1024)) ∧
  ((1 ≤ file.size ∧ file.size ≤ 1024) → n = file.size ∧
    (∀ i, i < file.size → userMappedByte y.cpu.external (dst+i) (baByte file i) 0) ∧
    ProcessView.Frame 0 x y (ProcessView.Buffer x 0 dst file.size))

variable {w : InitialWorld} {x d y : PlatformState} {r : Addr}

private theorem Receipt.frame (h : Receipt w x r d)
    (tree : UserState.Tree x.cpu.external 0)
    (keep : Frame (FreshKeep 0) x.cpu.external d.cpu.external) :
    ProcessView.Frame 0 x d (ProcessView.Buffer x 0 (regRdi x.cpu).toNat
      (min (w.payload 3).size 1024)) := by
  have tables : Frame (c6iMetalLayout.slotTables 0).contains x.cpu.external d.cpu.external :=
    (FreshKeep.tables keep).mono fun _ hp => (UserState.PageReads.slot hp).1
  refine ⟨tables,?_,fun p hp skip => h.bytes p ⟨hp,skip⟩⟩
  intro v wr p
  have walk : walkUserVa d.cpu.external (c6iMetalLayout.slotPml4 0) v =
      walkUserVa x.cpu.external (c6iMetalLayout.slotPml4 0) v :=
    tree.holds.walk_frame tables _ _ _ _
  unfold userByteAddress
  rw [walk]

theorem Receipt.result (h : Receipt w x r d)
    (tree : UserState.Tree x.cpu.external 0)
    (keep : Frame (FreshKeep 0) x.cpu.external d.cpu.external)
    (later : ProcessView.Unchanged 0 d y) (value : y.cpu.GPR[0] = r) :
    Result w x y := by
  have written := afterCopy (h.frame tree keep) later
  dsimp only [Result,regRax]
  rw [value]
  refine ⟨⟨written.tables,written.mappings,?_⟩,h.count,?_⟩
  · intro p hp outside
    apply written.bytes p hp
    rintro ⟨i,lt,addr⟩
    exact outside ⟨i,Nat.lt_of_lt_of_le lt (Nat.min_le_right _ _),addr⟩
  · intro ok
    obtain ⟨len,data⟩ := h.copy ok
    rw [Nat.min_eq_left ok.2] at written
    refine ⟨len,?_,written⟩
    intro i lt
    obtain ⟨wr,p,addr,byte⟩ := data i lt
    exact ⟨wr,p,(later.mappings _ wr p).mp addr,
      (later.bytes p (userByteAddress_in_slot addr) id).trans byte⟩

end Kernel.Proofs.Direct.ProcessSwitch.Token
