import Kernel.Proofs.FamilyExecCommitPlan
import Kernel.Proofs.FamilyExecCommitLive
import Kernel.Proofs.AssemblyDenialHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.NetRun.Denial (LiveKept)
open Direct.NetRun.DenialVisit (Transfer)
open Assembly.Slice (ExitedStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b f : PlatformState} {k j n l : Nat} {ip : Addr}

theorem CommitEntry.transfer (cut : CommitEntry w e sig b k i ip j a)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (actual : traceWith e sig b l = f)
    (stop : ExecFreshVisit w e sig b k i l f ∨ ExitedStop w e sig b k i l f)
    (kept : LiveKept i (traceWith e sig b k).cpu.external f.cpu.external) :
    Transfer (traceWith e sig b) k l := by
  rintro u (refused | ⟨waiting,other⟩) _
  · rcases refused.2.2 with (hr | hr) | hr <;> rw [hr] at nr <;> contradiction
  obtain ⟨_,_,_,ent,_⟩ := cut.route
  have ne : u ≠ i := by
    intro eq
    subst u
    exact other ⟨ent.origin.entered.1,ent.origin.entered.2.1⟩
  have priv : f.cpu.CPL = 0 :=
    stop.elim (fun fresh => fresh.selected.ready.core.priv) fun exited => exited.1.ready.core.priv
  rw [actual]
  refine ⟨fun active => ?_,fun _ => kept u ne waiting.1 waiting.2⟩
  have bad := active.1
  rw [priv] at bad
  contradiction

theorem ExecBranchVisit.finishLive (v : ExecBranchVisit w e sig b k i j a n l f)
    (cut : CommitEntry w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (hb : Booted pin w e b) :
    ∃ cost, Resume.PlanCost e sig (ExecCommitTick w e sig b i) cost l f
      (fun q z => (ExecFreshVisit w e sig b k i q z ∨ ExitedStop w e sig b k i q z) ∧
        LiveKept i (traceWith e sig b k).cpu.external z.cpu.external) := by
  obtain ⟨t,d,load,route⟩ := v.route
  rcases route with ⟨_,first,call,base⟩ | ⟨_,_,exit⟩
  · have maps := ((load.mapStart first).mapPlan cut hb call base).map
      (Q := ExecCommitTick w e sig b i) fun _ _ _ _ _ hit => .inl (.inr (.inr (.inl hit)))
    obtain ⟨_,plan⟩ := RunGuardCold.Cost.bindVariable maps
      (S := fun q z => (ExecFreshVisit w e sig b k i q z ∨ ExitedStop w e sig b k i q z) ∧
        LiveKept i (traceWith e sig b k).cpu.external z.cpu.external) fun done => by
        obtain ⟨cost,_,tail⟩ := (load.mapped done).freshPlan cut words
        exact ⟨cost,(tail.map (Q := ExecCommitTick w e sig b i)
          fun _ _ _ _ _ hit => .inr hit).weaken fun fresh => ⟨.inl fresh,fresh.liveKept⟩⟩
    exact ⟨_,plan⟩
  · obtain ⟨cost,plan⟩ := (v.failed exit).exitedLive cut words
    exact ⟨cost,(plan.map (Q := ExecCommitTick w e sig b i)
      fun _ _ _ _ _ hit => .inl (.inr (.inr (.inr ⟨f,hit⟩)))).weaken
        fun out => ⟨.inr out.1,out.2⟩⟩

theorem commitTransfer (cut : CommitEntry w e sig b k i ip j a) (other : i ≠ 0)
    (inode : ∃ n, ExecPre.InodeSource a.cpu.external n ∧ n ≠ 2)
    (reply : memLoad a.cpu.external 0x123fee8 64 = Direct.Schedule.stackTF ∧
      memLoad a.cpu.external 0x123ff08 64 = Kernel.Proofs.Direct.SlotModel.Schedule.stride i ∧
      memLoad a.cpu.external 0x123ff48 64 = 0x2070b2)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecCommitTick w e sig b i) cost j a
      (fun q z => (ExecFreshVisit w e sig b k i q z ∨ ExitedStop w e sig b k i q z) ∧
        Transfer (traceWith e sig b) k q) := by
  obtain ⟨n,src,ordinary⟩ := inode
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have entry := (cut.loadPlan other src ordinary).map (Q := ExecCommitTick w e sig b i)
    fun _ _ _ _ _ s => .inl (.inl s)
  obtain ⟨u,loaded⟩ := RunGuardCold.Cost.bindVariable entry
    (S := ExecLoaded w e sig b k i j a n)
    (fun v => ⟨_,(v.physicalInode cut here.boot).map fun _ _ _ _ _ s => .inl (.inr (.inl s))⟩)
  obtain ⟨p,branch⟩ := RunGuardCold.Cost.bindVariable loaded
    (S := ExecBranchVisit w e sig b k i j a n) fun v => by
      obtain ⟨cost,plan⟩ := v.dispatch here.boot
      exact ⟨cost,plan.map fun _ _ _ _ _ s => .inl (.inr (.inr (.inl (.inl s))))⟩
  obtain ⟨q,plan⟩ := RunGuardCold.Cost.bindVariable branch
    (S := fun r z => (ExecFreshVisit w e sig b k i r z ∨ ExitedStop w e sig b k i r z) ∧
      LiveKept i (traceWith e sig b k).cpu.external z.cpu.external)
    fun v => v.finishLive cut (cut.replyWords reply) here.boot
  refine ⟨execImageCost i (view a) + 131115 + u + p + q,by omega,plan.history.weaken ?_⟩
  rintro l f ⟨span,_,stop,kept⟩
  exact ⟨stop,cut.transfer nr (span.traced cut.state cut.covered).2.1 stop kept⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
