import Kernel.Proofs.FamilyExecCommitResetCall
import Kernel.Proofs.FamilyExecCommitFxTrack
import Kernel.Proofs.NicAdminMacFillSlot

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Direct.RoleLoader (proc proc_nat tf tf_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {i : Fin 16} {x : View} {w : InitialWorld} {entry : Addr}

theorem execLowService {p : Addr} (lo : p.toNat < 2^30) :
    ¬ HighCert.ServicePage.contains p := by
  intro hit
  have := (Kernel.Proofs.Direct.UserState.slot_high hit).1
  omega

theorem ExecResetCall.trackS (h : ExecResetCall i entry x) :
    HighCert.ATrackS w (i ≠ 0) HighCert.physKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (Direct.Fill.cost 176) x
      (Direct.Fill.Post 0x123fe40 0x2017ca (tf i) 176 x) := by
  have base := proc_nat i
  have pos := tf_nat i
  have save : ∀ j, j < 8 → ¬ HighCert.physKeep (x.regs[4] - 8#64 + BitVec.ofNat 64 j) := by
    intro j hj hit
    rw [h.sp] at hit
    change HighCert.physKeep (0x123fe40 + BitVec.ofNat 64 j) at hit
    have low := HighCert.physKeep_low hit
    rw [addr_sum _ _ (by simp; omega)] at low
    simp only [BitVec.reduceToNat] at low
    omega
  have dest : ∀ j, j < 176 → ¬ HighCert.physKeep (tf i + bump j) := by
    intro j hj
    have ea : (tf i + bump j).toNat = (tf i).toNat + j := addr_sum _ j (by omega)
    exact execContextFree (i := i) (by omega) (by omega)
  exact (StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Fill.run_keepTameP
    (w := w) (C := i ≠ 0) (D := fun _ => False) (J := UserCopy.Bulk.slotStores true i)
    h.caller (by decide) (by decide) (fun _ => by omega) (fun _ => by omega) save dest).weaken
    fun _ post => post.1

variable [Kernel.Proofs.NetworkConfig]

theorem execFxTrackS (args : ExecFxArgs i x) (hw : valid w) (code : Immutable x.ram)
    (pres : Present x.ram) :
    HighCert.ATrackS w (i ≠ 0) HighCert.physKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (Direct.HighCopy.cost 512) x (ExecFxResult i x) := by
  have call := execFxCaller args code pres
  have base := proc_nat i
  have dest : Inside SlotModel.Workspace (proc i) 512 :=
    ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩
  have pos (k : Nat) (hk : k < 512) : (proc i + bump k).toNat = (proc i).toNat + k :=
    addr_sum _ k (by omega)
  have source (k : Nat) (hk : k < 512) : (0x20c040 + bump k).toNat < 0x20c578 :=
    (execFxRom.byte k hk).2
  refine HighCert.ATrackS.journal_outside
    (StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.HighCopy.memcpy_tameP call
      ?_ (Direct.HighCopy.input_stable (dest.mono fun _ h => SlotModel.Workspace.input h))
      (fun k hk _ _ => .inl (dest.byte k hk)) ?_ ?_ ?_ ?_
      (Direct.HighCert.OffKey.low hw (by decide)) (Direct.HighCert.OffKey.low hw (by omega))
      (by decide) (by decide))
  · intro k hk dma
    have := source k hk
    unfold Direct.HighCert.Dma at dma
    omega
  · intro _ k hk
    have := source k hk
    exact execLowService (by omega)
  · intro _ k hk
    have := pos k hk
    exact execLowService (by omega)
  · intro k hk
    have := pos k hk
    exact execContextFree (i := i) (by omega) (by omega)
  · exact fun _ hp stack => (Nat.not_le_of_gt (HighCert.physKeep_low hp)) stack.1

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
