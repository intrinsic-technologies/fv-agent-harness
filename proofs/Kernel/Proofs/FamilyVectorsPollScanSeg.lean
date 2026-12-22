import Kernel.Proofs.SysTransitionReadTrapPlan
import Kernel.Proofs.LiveNic
import Kernel.Proofs.FamilyVectorsPollEntryPark
import Kernel.Proofs.FamilyVectorsPollTables

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep WideKeep widen_kfree widen_klow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t : Addr} {k : Nat} {m0 m : Ram}

theorem insideP {P : Addr → Prop}
    (hP : ∀ p : Addr, 0x100000 ≤ p.toNat → p.toNat < 0x1220000 →
      ¬ Window (deadlineAddr i).toNat 8 p → P p) {a : Addr} {n : Nat} (lo : 0x100000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x1220000)
    (dl : (deadlineAddr i).toNat + 8 ≤ a.toNat ∨ a.toNat + n ≤ (deadlineAddr i).toNat) :
    Inside P a n :=
  ⟨by omega,lo,fun p l h => hP p (by omega) (by omega) (by unfold Window; omega)⟩

theorem pipeGoodP {P : Addr → Prop}
    (hP : ∀ p : Addr, 0x100000 ≤ p.toNat → p.toNat < 0x1220000 →
      ¬ Window (deadlineAddr i).toNat 8 p → P p)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0)
    (ends : FsRun.Ends m0) (fr : Frame P m0 m) :
    PipeGood i t k m := by
  intro _ small live kinds
  have dn : (deadlineAddr i).toNat = 0x20d210 + 912*i.val + 768 := field_nat i (by decide)
  have := i.isLt
  let d : Fin 32 := ⟨(fdWord t k m).toNat,by omega⟩
  have dnat := FsRecovery.descriptor_nat i d
  have hs : slotOf i t k m = memLoad m0 (fdAddr KernelLinkMap.pinned i d) 16 := by
    unfold slotOf
    rw [← slot_addr]
    have := slot_addr i d
    rw [this]
    exact fr.load (n := 16) (insideP hP (by omega) (by omega) (.inl (by omega)))
  obtain ⟨pos,le⟩ := live
  let j : Fin 128 := ⟨(slotOf i t k m).toNat - 1,by omega⟩
  have slot : (memLoad m0 (fdAddr KernelLinkMap.pinned i d) 16).toNat = j.val+1 := by
    rw [← hs]
    show _ = (slotOf i t k m).toNat - 1 + 1
    omega
  have fnat (off : Nat) (ho : off ≤ 8) :
      (openFileAddr KernelLinkMap.pinned j.val + BitVec.ofNat 64 off).toNat =
        0x211d60 + 24*j.val + off := by
    rw [← FsRun.linked_file]
    exact KernelObjects.FdPipe.Linked.fileField_toNat (by omega)
  have k4 : kindOf (slotOf i t k m) m =
      memLoad m0 (openFileAddr KernelLinkMap.pinned j.val + 4) 32 := by
    unfold kindOf
    rw [FsRun.linked_file]
    exact fr.load (n := 32) (insideP hP (by rw [fnat 4 (by decide)]; omega)
      (by rw [fnat 4 (by decide)]; omega) (.inl (by rw [fnat 4 (by decide)]; omega)))
  have tag : memLoad m0 (openFileAddr KernelLinkMap.pinned j.val + 4) 32 = 3 ∨
      memLoad m0 (openFileAddr KernelLinkMap.pinned j.val + 4) 32 = 4 := by
    rw [← k4]
    exact kinds.symm
  obtain ⟨p,obj,_,_,_⟩ := FsRun.active_pipe_load tables bal ends slot tag
  have o8 : objOf (slotOf i t k m) m =
      memLoad m0 (openFileAddr KernelLinkMap.pinned j.val + 8) 32 := by
    unfold objOf
    rw [FsRun.linked_file]
    exact fr.load (n := 32) (insideP hP (by rw [fnat 8 (by decide)]; omega)
      (by rw [fnat 8 (by decide)]; omega) (.inl (by rw [fnat 8 (by decide)]; omega)))
  rw [o8,obj]
  exact p.isLt

def LowKeep (i : Fin 16) (p : Addr) : Prop :=
  p.toNat < 0x1220000 ∧ ¬ Window (deadlineAddr i).toNat 8 p

theorem pollJ.dma (i : Fin 16) : ∀ p v, pollJ i p v → ¬ Direct.HighCert.Dma p := by
  rintro p v (ws | ss)
  · have b := ws.bounds
    intro d
    have := d.1
    have := d.2
    omega
  · exact SysTransition.slotStores_dma p v ss

theorem pollJ.nic {w : Kernel.Spec.World.InitialWorld} (hw : valid w) (i : Fin 16) :
    ∀ p v, pollJ i p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  rintro p v (ws | ss)
  · exact LiveNic.outside hw p (Workspace.input ws)
  · exact SysTransition.slotStores_nic hw p v ss

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
