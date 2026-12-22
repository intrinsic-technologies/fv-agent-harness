import Kernel.Proofs.ProcessPipeVectorSegments
import Kernel.Proofs.ProcessPipeCallWritePhase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeVector
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {x : View} {sp ret : Addr} {t j : Nat} {a c b : PlatformState}
  {o : StepObs}

theorem writeStep (hw : valid w) (step : WriteVisit C w e sig x i sp ret t a c o) :
    CheckAt w e sig C (HighCopy.PoolLog w) i x true j b t a c o := by
  constructor
  · refine ⟨⟨step.1.1,ParkKeep.writeRows hw step.1.1.1 ?_⟩,step.2⟩
    rcases step.1.2.1 with full | ⟨rest,q,_,_,_,room,eff⟩
    · exact .inl ⟨⟨fun _ _ mem hp => full.1.1 _ _ mem hp.phys,full.1.2⟩,full.2⟩
    exact .inr ⟨⟨⟨fun _ _ mem hp => rest.1.1 _ _ mem hp.phys,rest.1.2⟩,rest.2⟩,
      q,eff.rows room⟩
  rintro s rfl rfl k p wr data commit
  have ne := different commit
  obtain ⟨path,_,_,room,eff⟩ := WriteVisit.changed hw step ne
  refine ⟨?_,ProcessPipeCall.writeSelected path⟩
  obtain ⟨_,before,after,_⟩ := ProcessPipeCall.measuredWrite eff room ne
  have dir := direction commit
  cases wr
  · change ProcessView.Rings.count s (t+1) p < ProcessView.Rings.count s t p at dir
    omega
  · rfl

theorem scalarWrite (he : EnvValid c6iMetalLayout e) (Ci : C → i ≠ 0)
    (src : DwordCompare.Write.Source w i sp ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (channels : FsRun.SameChannels x.ram (view a).ram) (fd : (view a).regs[6] = x.regs[6]) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CheckAt w e sig C (HighCopy.PoolLog w) i x true j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (DwordCompare.Write.RawPost w (view a) i sp ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,plan⟩ := writeVisitPlan (sig := sig) (j := j) he ready.world Ci src ready seg kc
  refine ⟨n,pos,plan.map ?_⟩
  intro _ _ _ _ _ step
  have out := writeStep (j := j) (b := a) ready.world step
  exact ⟨out.1,out.2.outer channels fd⟩

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
