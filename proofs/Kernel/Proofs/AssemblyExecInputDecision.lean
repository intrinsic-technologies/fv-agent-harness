import Kernel.Proofs.AssemblyExecInputSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.FsRun (Records TableBytes RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs
open Assembly.Slice (ExecClosed)
open SlotModel.HighCert (ExecTickS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {u z : View}

theorem dispatchDecisionS (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : SysTransition.IssuedCall w e sig b j i n ip)
    (mem : restricted w (traceWith e sig b (j+1)).cpu.external)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (nr : regRax (traceWith e sig b j).cpu = 23) (cap : ¬ ExecClosed i (traceWith e sig b) j) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (PreCheckS i w e sig) cost k a
      (PreResult w e i a) := by
  have hw := ent.selected.ready.world
  have res := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have pool := (BootLayout.resourcePidSpan hw res.1 res.2 pre).1.pool
  have prefixSteps : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (j+1)
      (traceWith e sig b (j+1)) k a := pre.map fun _ _ _ _ _ hit => .inl hit
  have hm : restricted w a.cpu.external :=
    prefixSteps.fold (fun _ d => restricted w d.cpu.external) mem
      fun _ _ _ _ prev _ hit =>
        prev.frame ((hit.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨t,pos,run⟩ := dispatchSourcePlanS he handler src call mem pre ent nr cap
  suffices ∃ d, Resume.PlanCost e sig (PreCheckS i w e sig) (t+d) k a (PreResult w e i a) by
    obtain ⟨d,plan⟩ := this
    exact ⟨t+d,by omega,plan⟩
  apply RunGuardCold.Cost.bindVariable (run.history.map (Q := PreCheckS i w e sig)
    fun _ _ _ _ _ hit => Or.inl hit)
  rintro l c ⟨path,_,u,route,tabs,slot,sel,dma,z,mt,stable,refused|next⟩
  · obtain ⟨v,fail,nb,kept⟩ := refused
    exact ⟨0,.here ⟨u,route,tabs,slot,sel,dma,.inl ⟨z,v,mt,fail,nb,kept⟩⟩⟩
  · obtain ⟨p,r,small,other,entry,args,_,kept⟩ := next
    have full := validatorPool hw pool (path.map fun _ _ _ _ _ hit => hit.old) stable hm
    obtain ⟨source,size⟩ := validatorSource hw tabs full kept small other entry
    have plan := runValidateS (k := l) (sig := sig) (PreCheckS.memory hw hm path) he route slot sel dma mt stable
      small other entry args kept source size
    exact ⟨_,plan.weaken fun out => ⟨u,route,tabs,slot,out⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
