import Kernel.Proofs.FamilyExecCommitRax

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule GuardBytes state_field slotNum)
open Assembly.Slice (PeerImage)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t : Nat} {ip : Addr}

theorem ExecRestoring.survivors (v : ExecRestoring w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) :
    ExecSurvivors i a.cpu.external f.cpu.external := by
  refine (ExecSurvivors.ofHeader vec.toExecStackState.header).trans ?_
  intro u ne
  apply v.frame.mono
  intro q hp
  have h := hp.bounds
  exact .inr (.inl ⟨u,ne,by unfold Window at h ⊢; omega⟩)

theorem ExecRestoring.fresh (v : ExecRestoring w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitEntry w e sig b k i ip j a)
    (sch : AtSchedule (view f)) : ExecFreshVisit w e sig b k i l f := by
  have peers := v.survivors vec
  have guard : Frame GuardBytes a.cpu.external f.cpu.external :=
    (vec.toExecStackState.header.mono fun _ hp => ExecHeader.guard hp).trans
      (v.frame.mono fun _ hp => ExecRestoreBytes.guard hp)
  have active : Schedule.current f.cpu.external = (slotNum i).setWidth 32 :=
    (guard.load (a := 0x20d1f0) (n := 32)
      ⟨by decide,by decide,fun _ lo hi => .inl ⟨lo,hi⟩⟩).trans cut.current
  have run := v.runnable vec cut
  rw [state_field] at run
  exact cut.freshVisit peers ⟨v.toExecKernelVisit.history cut,v.seen,sch,active,run,
    ⟨_,_,v.context,vec.elfBounds.1,vec.low⟩,v.unowned,PeerImage.loaded v.context,
    cut.others peers,v.selected,v.data,v.conditions,v.common,v.registered,v.resources⟩

theorem ExecCommitted.freshPlan (v : ExecCommitted w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitEntry w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) 37 l f (ExecFreshVisit w e sig b k i) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have plan := v.toExecRestoring.toExecKernelVisit.finishLeafPlan here.boot
    (v.success vec cut words) fun post mt => by
      have mem := execRaxActual post.2 mt
      exact ⟨mem.frame.mono (fun _ => .inl),mem.breaks⟩
  apply plan.weaken
  rintro u c ⟨next,z,⟨sch,eq⟩,mt⟩
  have mem := execRaxActual eq mt
  have state : ExecRestoring w e sig b i j a d.cpu.external u c :=
    ⟨next,mem.context v.context,mem.unowned v.unowned,v.frame.trans mem.frame⟩
  exact state.fresh vec cut ⟨mt.pc.trans sch.pc,by rw [mt.regs,sch.sp],by rw [mt.regs,sch.tf],
    (mt.mem.load (by direct_bounds)).trans sch.ret⟩

def execFreshCost : Nat := execResetCost + (7 + 15) + (3 + 37)

theorem ExecVectors.freshPlan (vec : ExecVectors w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    Resume.PlanCost e sig (ExecRestoreTick i w e sig) execFreshCost t d
      (ExecFreshVisit w e sig b k i) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  refine (vec.restorePlan cut).bind (m := 3 + 37) fun v => ?_
  have tail := (v.breakPlan vec here.boot).bind (m := 37) fun written =>
    written.freshPlan vec cut words
  exact tail.map fun _ _ _ _ _ step => .inl step

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
