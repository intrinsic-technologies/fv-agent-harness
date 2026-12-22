import Kernel.Proofs.NicAdminMacLoop
import Kernel.Proofs.NicAdminAttrInstall
import Kernel.Proofs.NicAdminAttrMemcpy
import Kernel.Proofs.EgressRunTemplate

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Config
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry NicExec EntryRestore.Handoff
open SlotModel.EgressRun.Filter (Template filter_cell)
open IngressFilter (cfgPtr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {x y z : View} {m r : Ram} {p : Addr} {w : InitialWorld}

def kept (w : InitialWorld) (p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window 0x123fd50 16 p ∧ ¬ Window 0x62a9c0 22 p

omit [Kernel.Proofs.NetworkConfig] in
theorem kept.table (hw : valid w) (hp : BootPT.area p) : kept w p := by
  refine ⟨Inputs.stable hw (Inputs.tables hp),?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem kept.source (hw : valid w) (j : Fin 6) : kept w (0x123feb8 + bump j.val) := by
  have area : Inside Workspace 0x123feb8 6 := by direct_bounds
  refine ⟨Inputs.stable hw (.inl (area.byte j.val j.isLt)),?_⟩
  unfold Window bump
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem cell (hw : valid w) {i : Nat} (hi : i < 22) :
    Resume.StableByte w (cfgPtr + bump i) := by
  have area : Inside Workspace cfgPtr 22 := by unfold cfgPtr; direct_bounds
  exact Inputs.stable hw (.inl (area.byte i hi))

theorem portFrame (m : Ram) : Frame (fun p => ¬ Window 0x62a9d4 2 p) m
    (memStore m 0x62a9d4 Kernel.Proofs.selectedDestination.peerPort.toBitVec) :=
  Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

theorem installFrame (m : Ram) :
    Frame (fun p => ¬ Window 0x62a9cc 10 p) m (installed m) := by
  refine Frame.trans (Frame.afterWrite m 0x62a9cc addresses (.refl _) (by decide) ?_)
    ((portFrame _).mono ?_)
  · intro p hp lo hi
    change 0x62a9cc ≤ p.toNat at lo
    change p.toNat < 0x62a9d4 at hi
    unfold Window at hp
    omega
  · intro p hp
    unfold Window at hp ⊢
    omega

theorem installedPair (m : Ram) : BusMemory.ValueAt (installed m) 0x62a9cc addresses := by
  have v : BusMemory.ValueAt (memStore m 0x62a9cc addresses) 0x62a9cc addresses :=
    memStore_getElem?_self_of_le m _ _ (by decide)
  refine v.frame (portFrame _) ?_
  intro i hi
  change i < 8 at hi
  unfold Window
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem installedPort (m : Ram) : BusMemory.ValueAt (installed m) 0x62a9d4 Kernel.Proofs.selectedDestination.peerPort.toBitVec :=
  memStore_getElem?_self_of_le _ _ _ (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem fieldCopy {n : Nat} {v : BitVec n} {start : Nat}
    (dest : BusMemory.ValueAt m (cfgPtr + bump start) v)
    (src : BusMemory.ValueAt r (0x20c3c0 + bump start) v)
    (i : Nat) (lo : start ≤ i) (hi : i < start + n/8) :
    peek m (cfgPtr + bump i) = peek r (0x20c3c0 + bump i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  have lt : j < n/8 := by omega
  rw [← bump_add,← BitVec.add_assoc,← BitVec.add_assoc]
  exact (dest j lt).trans (src j lt).symm

theorem template (pre : Peer x y) (code : Immutable x.ram) : Template (installed y.ram) := by
  apply Template.ofCopy code
  intro j hj field
  rcases field with small | large
  · have sep : ¬ Window 0x62a9cc 10 (cfgPtr + bump j) := by
      unfold Window cfgPtr bump
      rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
      simp only [BitVec.reduceToNat]
      omega
    exact (installFrame y.ram _ sep).trans (pre.copied j small)
  by_cases low : j < 20
  · exact fieldCopy (start := 12) (installedPair y.ram) (addressFile.bytes code)
      j large low
  · exact fieldCopy (start := 20) (installedPort y.ram) (Console.Report.peerPort.bytes code)
      j (by omega) hj

theorem Peer.frameInstalled (pre : Peer x y) :
    Frame (kept w) x.ram (installed y.ram) := by
  refine (pre.frame.mono ?_).trans ((installFrame _).mono ?_)
  · intro p hp
    exact ⟨hp.2.1,fun small => hp.2.2 (by unfold Window at *; omega)⟩
  · intro p hp
    have := hp.2.2
    unfold Window at this ⊢
    omega

theorem templateAfter (hw : valid w) (before : Template m) (fr : Frame (Mac.Copy.Kept w) m r) :
    Template r := by
  intro j hj hf
  have away : ¬ Window 0x62a9c6 6 (cfgPtr + bump j) := by
    unfold Window cfgPtr bump
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  exact (fr _ ⟨cell hw hj,away⟩).trans (before j hj hf)

end Kernel.Proofs.Direct.NicAdmin.Attr.Config
