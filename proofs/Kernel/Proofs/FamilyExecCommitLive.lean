import Kernel.Proofs.FamilyExecCommitFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.NetRun.Denial (LiveKept)
open Assembly.Slice (ExitedStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d f z : PlatformState} {k j n l t : Nat} {ip : Addr}

theorem ExecReturned.liveKept (r : ExecReturned w e sig i f t z n d)
    (v : ExecFailed w e sig b i j a l f) (h : ExecOrphan w e sig i l f t z)
    (cut : CommitEntry w e sig b k i ip j a) :
    LiveKept i (traceWith e sig b k).cpu.external d.cpu.external := by
  intro u ne run pending
  obtain ⟨_,_,scan,_,_,fr⟩ := r.route
  have before := cut.survivors.trans (ExecSurvivors.ofHeader v.header)
  have runnable := (before.state ne).trans run
  have st : (Direct.ProcessRun.field f u Direct.ProcessRun.lm.procStateOff).toBitVec =
      (1 : UInt32).toBitVec :=
    (Direct.ProcessRun.field_load f u (off := 688) (by decide)).symm.trans runnable
  have live : Transport.live Direct.ProcessRun.lm f u := .inl (UInt32.toBitVec_inj.mp st)
  have sf := FaultDispatch.exitSurvivorFrame execExitStack h.entry scan.mem fr ne live
  have keep : Orphan.state d.cpu.external u = Orphan.state f.cpu.external u :=
    Orphan.identity_state (sf.mono fun _ hp => .inr hp)
  exact ⟨keep.trans runnable,(before.pendingKept u ne run pending).survivor sf⟩

theorem ExecFailed.exitedLive (v : ExecFailed w e sig b i j a l f)
    (cut : CommitEntry w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (ExecExitTick w e sig b f i) cost l f
      (fun n d => ExitedStop w e sig b k i n d ∧
        LiveKept i (traceWith e sig b k).cpu.external d.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have first := (v.cleanupPlan cut).map (Q := ExecExitTick w e sig b f i)
    fun _ _ _ _ _ hit => .inl hit
  obtain ⟨_,plan⟩ := RunGuardCold.Cost.bindVariable first.history
    (S := fun n d => ExitedStop w e sig b k i n d ∧
      LiveKept i (traceWith e sig b k).cpu.external d.cpu.external) fun post => by
      obtain ⟨path,_,h⟩ := post
      have last := (h.returnPlan v here.boot words).map (Q := ExecExitTick w e sig b f i)
        fun _ _ _ _ _ hit => .inr hit
      exact ⟨_,last.history.weaken fun out =>
        ⟨out.2.2.exited v h cut (path.trans out.1),out.2.2.liveKept v h cut⟩⟩
  exact ⟨_,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
