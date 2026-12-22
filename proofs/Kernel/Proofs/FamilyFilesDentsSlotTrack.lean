import Kernel.Proofs.FamilyFilesDentsTransfer
import Kernel.Proofs.NicAdminMacFillSlot
import Kernel.Proofs.NicAdminMacCopySEntry
import Kernel.Proofs.FamilyFilesDentsEmit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

section Clear
variable {j i : Nat} {x : View} {r : Ram}

theorem DentsFill.trackS (a : DentsFill j i r x) (room : j < 56) (w : InitialWorld)
    (slot : Fin 16) :
    HighCert.ATrackS w (slot ≠ 0) SysTransition.PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true slot) (Direct.Fill.cost 72) x
      (Direct.Fill.Post 0x123feb0 0x204518 (dentsAddr j) 72 x) := by
  have c := a.fill
  have dst := dentsAddrNat room
  have sp : x.regs[4] - 8#64 = 0x123feb0 := by rw [c.sp]; rfl
  refine (StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Fill.run_keepTameP
    (w := w) (C := slot ≠ 0) (K := SysTransition.PhysKeep) (D := fun _ => False)
    (J := UserCopy.Bulk.slotStores true slot) c (by decide) (by decide)
    (fun _ => by omega) (fun _ => by omega) ?_ ?_).weaken (fun _ h => h.1)
  · intro t ht
    rw [sp]
    apply SysTransition.PhysKeep.not_high
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · intro t ht
    unfold bump
    apply SysTransition.PhysKeep.not_buffer
    all_goals rw [addr_sum _ _ (by omega)]; omega

end Clear

variable {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {c : PlatformState}
    {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {j : Nat}

variable [Kernel.Proofs.NetworkConfig]

theorem DentsCopy.trackS (a : DentsCopy rs m n j (view c)) (bound : j ≤ 56)
    (caller : rs[7] = Transport.proc KernelLinkMap.pinned i) (ctx : CopyContext w e i c) :
    ∃ cost, HighCert.ATrackS w (i ≠ 0) SysTransition.PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (cost+1) (view c) (DentsResult i rs[2] j (view c)) := by
  have hw := ctx.ready.world
  obtain ⟨cost,run⟩ :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry hw (view c).ram i rs[2]
      (BitVec.ofNat 64 (72*j))
  refine ⟨cost,?_⟩
  have low := dentsLow bound ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view c) = 0x629980 := by
    simp [Direct.UserCopy.Bulk.user,a.src]
  have outside : StackCopy.RxOutAt (view c).regs[2] := by
    rw [a.src]
    unfold StackCopy.RxOutAt
    decide
  apply HighCert.ATrackS.journal_outside
  refine run (a.request caller ctx.resident.layout) ?_ ?_ id ?_
    SysTransition.phys_kstack (fun _ hp => hp.lt32) ?_ (fun _ _ => low.offKey hw) outside
  · intro _ _
    rw [src]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ _ _ hit => ⟨rfl,hit⟩
  · intro _ t ht hit
    have hi := (dentsByte bound t ht).2
    have lo := (UserState.slot_high hit).1
    omega
  · intro t ht
    obtain ⟨lo,hi⟩ := dentsByte bound t ht
    exact SysTransition.PhysKeep.not_buffer lo hi

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
