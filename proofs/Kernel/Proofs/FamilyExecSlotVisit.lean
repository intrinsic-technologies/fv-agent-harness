import Kernel.Proofs.FamilyPathsSlotGuard
import Kernel.Proofs.NicAdminMacTrapRxCheck
import Kernel.Proofs.NicAdminMacFollowSlot
import Kernel.Proofs.SysTransitionCopyOutEntry
import Kernel.Proofs.SysTransitionSlotReplayPath
import Kernel.Proofs.FamilyExecCommitMapped
import Kernel.Proofs.FamilyVmPhysMapVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

abbrev SlotTameS (i : Fin 16) (K : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  SlotModel.SysTransition.WithRx (SlotModel.NanoTime.Sys.WithControl
    (SlotModel.HighCert.KernelCode.Checked (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true i)
      w e sig (SlotModel.HighCert.TameCheckS (i ≠ 0) K (fun _ => False)
        (SlotModel.UserCopy.Bulk.slotStores true i) w e sig)))

theorem SlotTameS.old {i : Fin 16} {K : Addr → Prop} {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {k : Nat} {a c : PlatformState} {o : StepObs}
    (hit : SlotTameS i K w e sig k a c o) : SlotTameK i K w e sig k a c o :=
  ⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩

end Kernel.Proofs.Direct.Assembly.Slice

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects PassiveAccess VisitInvariant)
open Assembly.Slice (SlotTameS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b : PlatformState} {k : Nat}

theorem slotVisitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : SlotTameS i HighCert.physKeep w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (other : i ≠ 0) (model : BootPair.ModelReplay w e sig k (traceWith e sig b k))
    (root : (traceWith e sig b k).cpu.CR3 = c6iMetalLayout.slotPml4 i) :
    PassiveEffects VisitInvariant w e sig b k := by
  have hw : valid w := hb.1
  have old : ExecPhysElf i w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k) := ⟨hit.old,model,root⟩
  have tr := old.1.1.1
  have fr := SlotModel.Selected.physPassive hw tr old.1.1.2.1.2
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inl (.inr hp)
  have pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inl hp)
  have clock : Frame NanoTime.Sys.clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := fr.mono fun _ hp => .inr (.inr (.inl hp))
  have off : ∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig k) (traceWith e sig b k)) →
      ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q := by
    intro q v mem nic
    have store := tr.trace.journal mem (SlotModel.Workspace.device hw nic)
      (fun h => InterruptFrame.off_nic hw h nic)
    have := Nat.le_trans (c6iMetalLayout_slotBounds i).1 store.2.1
    have := SlotModel.Selected.nicLow hw nic
    omega
  have access : PassiveAccess e sig b k :=
    SysTransition.edgeAccess tr.priv.1 (HighCert.SlotEdgeK.protected hb rfl edge hit.1.1.2.2 other)
  refine ⟨⟨SysTransition.receiveCopy_of_safe hit.2,access,SlotModel.Selected.ioOff hw off _,
    (fr.mono fun _ hp => .inr (.inr (.inr hp))),
    (SysTransition.NoRowChange.fileCopy hw tr (fun q v mem hp =>
      old.1.1.2.1.2 q v mem (HighCert.physKeep_park hp))).actual⟩,clock,roles,pid,?_⟩
  exact Direct.NetRun.DenialVisit.VisitInvariant.ordinary hb edge (old.tame.guarded hw)
    (old.tame.strong b).1.2 tr.priv.2 roles pid clock

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
