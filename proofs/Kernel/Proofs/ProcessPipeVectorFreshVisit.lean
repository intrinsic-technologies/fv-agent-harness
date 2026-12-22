import Kernel.Proofs.ProcessPipeVectorFreshRoute
import Kernel.Proofs.ProcessPipeVectorFreshBody
import Kernel.Proofs.ProcessPipeCallArgs
import Kernel.Proofs.ProcessLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (kept_roles kept_files Replied readvFreshEntry writevFreshEntry finishAt)
open Assembly.Slice (RetryNumber)
open ProcessPipeCall (changed freshArguments selectedFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k j u n t : Nat} {i : Slot} {ip : Addr} {dir : Bool}

theorem Dispatched.issue (h : Dispatched w e sig b j i ip u a)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (first : FirstUser (Execution.traceWith e sig b) k)
    (number : nr (Execution.traceWith e sig b) j = scalar dir + 2) :
    FreshIssue (Execution.traceWith e sig b) k j i dir a := by
  obtain ⟨_,d,x,_,ent,hist,_,_,_,_,_,_,fresh,hd,mt⟩ := h
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have cv := sim.covered.mpr call.covered
  have eq := sim.state (cv.mono (Nat.le_succ j))
  have issued : Call pin (Execution.traceWith e sig b) i j := by
    unfold Call Transport.entered
    rw [eq,sim.state cv]
    exact ent.origin.entered
  have frame := hist.fold (fun _ c => Frame RunGuardCold.Fresh.HistKept x.cpu.external c.cpu.external)
    (.refl _) fun _ _ _ _ old _ step => old.trans step.1.frame
  have files : Frame Registry.fileBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    (ent.frame.mono fun _ hp => FsRun.Records.input (FsRun.records_of_files hp)).trans
      (frame.mono kept_files)
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    (ent.frame.mono fun _ hp => .inl (ProcessRun.role_workspace hp)).trans (frame.mono kept_roles)
  refine ⟨first,ProcessLaunch.topology entry.here.boot first,
    Nat.le_of_not_lt fun lt => first.2 j lt issued.1,issued,number,?_,?_,?_,?_⟩
  · rw [eq]
    exact entry.src.resources.tables.balanced
  · rw [eq]
    exact (freshArguments ent.origin fresh hd mt).fd
  · rw [eq]
    exact fun _ sel => selectedFrame (FsRun.SameChannels.of_files fun p hp => (files p hp).symm) sel
  unfold pid
  rw [eq]
  exact ProcessRun.role_eq roles i (by decide) (by decide)

end Kernel.Proofs.Direct.ProcessPipeVector
