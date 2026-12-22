import Kernel.Proofs.FamilyFilesDentsEmitSites
import Kernel.Proofs.KernelObjects.Ramfs.Addresses
import Kernel.Proofs.AssemblyDriverFramedRule

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.KernelObjects.Ramfs (ofNat_shl3)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def DentsRange (a : Addr) (len : Nat) : Prop :=
  0x629980 ≤ a.toNat ∧ a.toNat + len ≤ 0x62a980

def dentsBufferKeep (p : Addr) := Inputs p ∧ ¬ Window 0x629980 4096 p

variable {j t n len : Nat} {a c : Addr} {r s : Ram}

theorem DentsRange.header (room : j < 56) (lo : 0x629980 ≤ c.toNat)
    (hi : c.toNat + len ≤ 0x62998b) :
    DentsRange (BitVec.ofNat 64 (8*j) + (BitVec.ofNat 64 (8*j) <<< 3) + c) len := by
  unfold DentsRange
  rw [ofNat_shl3,← BitVec.ofNat_add,BitVec.add_comm,addr_sum _ _ (by omega)]
  omega

theorem DentsRange.name (room : j < 56) (limit : t < 60) :
    DentsRange (BitVec.ofNat 64 (72*j) + BitVec.ofNat 64 t + 0x62998b#64) 1 := by
  unfold DentsRange
  rw [← BitVec.ofNat_add,BitVec.add_comm,addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem DentsRange.area (h : DentsRange a len) : Inside Workspace a len := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem DentsRange.protected (v : BitVec n) (h : DentsRange a (n/8)) :
    Avoids SysTransition.Driver.Framed.Protected (Write.store a v).journal := by
  obtain ⟨lo,hi⟩ := h
  apply SysTransition.Driver.Framed.LoaderBoundary.protectedConst
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  all_goals exact decide_eq_true (by omega)

theorem DentsRange.store (v : BitVec n) (h : DentsRange a (n/8))
    (fr : Frame dentsBufferKeep r s) : Frame dentsBufferKeep r (memStore s a v) := by
  obtain ⟨lo,hi⟩ := h
  exact Frame.afterWrite _ _ _ fr (by omega) fun _ hp l u => hp.2 ⟨by omega,by omega⟩

theorem dentsBufferSaved (fr : Frame dentsBufferKeep r s) :
    memLoad s 0x123fec0 64 = memLoad r 0x123fec0 64 := by
  apply fr.load
  refine ⟨by decide,by decide,fun p lo hi => ?_⟩
  simp only [BitVec.reduceToNat] at lo hi
  exact ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),by unfold Window; omega⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
