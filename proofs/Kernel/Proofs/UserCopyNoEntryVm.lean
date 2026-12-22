import Kernel.Proofs.UserCopyNoEntryKill
import Kernel.Proofs.UserCopyNoEntryVmReload
import Kernel.Proofs.UserCopyNoEntryVmSteps
import Kernel.Proofs.FamilyVmPhysQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 10000000

open Kernel.Spec.Platform Kernel.Spec.Execution

omit [Kernel.Proofs.NetworkConfig] in
theorem NoPlan.bindIndexed {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
    {R : Resume.Post} {S : Nat → Resume.Post} {i n : Nat} {x : PlatformState}
    (p : NoPlan e sig P n i x R)
    (next : ∀ {j y}, R j y → ∃ m, NoPlan e sig P m j y (S m)) :
    ∃ m, NoPlan e sig P (n+m) i x (S m) :=
  RunGuardCold.Cost.bindIndexed p next

copy_plain_replay Kernel.Proofs.CopyFdReply [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.CopyGuard.Fs.Proof,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.fileLeaf => Kernel.Proofs.Direct.CopyGuard.Fs.fileLeaf
] in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.replyPlan

namespace NonCopy
open X86.Machine Kernel.Spec Kernel.Spec.World
open SlotModel SlotModel.SysTransition
open NetRun.DenialVisit (Widen)
open RunGuardCold.Fresh (HistKept)
open Direct.LoaderBoundary (AvoidCert)

omit [Kernel.Proofs.NetworkConfig] in
theorem fileLeaf {n : Nat} {x : View} {Q : View → Prop}
    (proof : Driver.Framed.NoCopy.Proof n x Q) : AvoidCert (Widen HistKept) ScanMark n x Q := by
  have sub : ∀ p, Widen HistKept p → Driver.Framed.Protected p := by
    rintro p (hist|extra)
    · exact .inl (.inl hist)
    rcases Driver.Framed.fromGuard extra with guard | words
    · exact .inl (.inl (.inl (.inl guard)))
    · exact .inr words
  exact SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.1.original,site.1.1.mxcsr⟩,site.1.1.skip⟩,site.2⟩) (proof.mono sub)

theorem followScan {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
    {b : PlatformState} {n : Nat} {x : View} {Q : View → Prop} {P : Addr → Prop}
    (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : AvoidCert P ScanMark n x Q)
    (mt : Matches x (view b)) :
    NoPlan e sig (Registry.PC.Avoid.OtherStep P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  refine Resume.PlanCost.map (CopyGuard.followKernel handler h seg inp proof mt) ?_
  intro _ _ _ _ _ step
  have t := step.1
  exact ⟨⟨⟨⟨t.kernel,t.safe,t.frame,t.mxcsr,t.control,
    t.stores.imp_right fun log => log.mono fun _ h => h.1⟩,t.skip⟩,t.rx⟩,step.2⟩

end NonCopy

copy_row_replay [
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.fileLeaf => Kernel.Proofs.Direct.CopyGuard.NonCopy.fileLeaf,
  Kernel.Proofs.Registry.PC.Avoid.followOther => Kernel.Proofs.Direct.CopyGuard.NonCopy.followScan
] in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.entryPlan

copy_row_replay [
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindIndexed => Kernel.Proofs.Direct.CopyGuard.NoPlan.bindIndexed,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.replyPlan =>
    Kernel.Proofs.CopyFdReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.replyPlan,
  Kernel.Proofs.Direct.Resume.PlanCost.onTrace => Kernel.Proofs.Direct.CopyGuard.NoPlan.onTrace,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry => Kernel.Proofs.Direct.CopyGuard.noCostCarry,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRun =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRunU,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRun.mk =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRunU.mk,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRun.run =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRunU.run,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRun =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRunU,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRun.mk =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRunU.mk,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRun.run =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PRRunU.run,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.preloadOnce =>
    Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.preloadOnceU,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.follow =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLU.follow,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapPagePhys =>
    Kernel.Proofs.CopyVM.Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapPagePhys,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapHugePhys =>
    Kernel.Proofs.CopyVM.Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapHugePhys
] in Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.memoryQueueRow

theorem memoryQueueRow : QueueRow (fun r _ _ _ => 18 ≤ r ∧ r ≤ 20) AnswerStop :=
  @queueOf inferInstance (fun r _ _ _ => 18 ≤ r ∧ r ≤ 20) AnswerStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.memoryQueueRow inferInstance)

end Kernel.Proofs.Direct.CopyGuard
