import Kernel.Proofs.UserCopyExecStart
import Kernel.Proofs.UserCopyExecLookup
import Kernel.Proofs.UserCopyCallerExecVectors
import Kernel.Proofs.UserCopyExecValidate
import Kernel.Proofs.AssemblyExecInputDecision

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
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr}

theorem PreCheckS.onTrace {R : Resume.Post}
    (run : CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (PreCheckS i w e sig) n k a R)
    (hw : valid w) (mem : restricted w a.cpu.external)
    (actual : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (active : CopyGuard.Active (traceWith e sig b) i k) :
    Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (PreCheckS i w e sig)) n k a
      (fun l c => CopyGuard.Active (traceWith e sig b) i l ∧ R l c) := by
  refine (Resume.PlanCost.onTrace run actual cov
    (H := fun j x => CopyGuard.Active (traceWith e sig b) i j ∧ restricted w x.cpu.external)
    (Q := CopyGuard.WithBoundary e sig b (PreCheckS i w e sig)) ⟨active,mem⟩ ?_).weaken
      (fun out => ⟨out.2.2.2.1,out.1⟩)
  rintro t x y o edge ⟨step,away,site⟩ eq _ ⟨live,keep⟩
  subst x
  have priv := (PreCheckS.checked b hw keep edge step).2.priv
  exact ⟨⟨step,CopyGuard.Boundary.ofSite rfl site live⟩,
    live.next priv away,PreCheckS.restrictedStep b hw keep edge step⟩

theorem dispatchDecisionU (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : SysTransition.IssuedCall w e sig b j i n ip)
    (mem : restricted w (traceWith e sig b (j+1)).cpu.external)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (nr : regRax (traceWith e sig b j).cpu = 23) (cap : ¬ ExecClosed i (traceWith e sig b) j) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig
      (CopyGuard.WithBoundary e sig b (PreCheckS i w e sig)) cost k a
      (fun l c => CopyGuard.Active (traceWith e sig b) i l ∧ PreResult w e i a l c) := by
  have hw := ent.selected.ready.world
  have res := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have atDispatch := BootLayout.resourcePidSpan hw res.1 res.2 pre
  have prefixSteps : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (j+1)
      (traceWith e sig b (j+1)) k a := pre.map fun _ _ _ _ _ hit => .inl hit
  have init : restricted w a.cpu.external :=
    prefixSteps.fold (fun _ d => restricted w d.cpu.external) mem
      fun _ _ _ _ prev _ hit =>
        prev.frame ((hit.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  have first := resolveStartPlanU he ent atDispatch.2 nr cap
  suffices ∃ t, Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (PreCheckS i w e sig))
      (210+t) k a (fun l c => CopyGuard.Active (traceWith e sig b) i l ∧ PreResult w e i a l c) by
    obtain ⟨t,path⟩ := this
    exact ⟨210+t,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable (first.history.map
    (Q := CopyGuard.WithBoundary e sig b (PreCheckS i w e sig))
    fun _ _ _ _ _ hit => ⟨.inl (.inl hit.1),hit.2⟩)
  rintro l c ⟨path,_,active,sel,back,u,z,route,caller,ret,start,mt,_⟩
  obtain ⟨cov,actual,_⟩ := path.traced ent.state ent.covered
  have front := path.map (Q := ExecTickS w e sig) fun _ _ _ _ _ hit => Or.inl hit.1
  have hm := PreCheckS.memory hw init front
  have before := handlerTables src ent route start mt sel
  obtain ⟨cm,slot,cwd,parents,key⟩ := lookupInputs src ent cap route start mt sel
  obtain ⟨t,_,run⟩ := lookupPlanU (k := l) he handler sel back hm start mt caller cm slot
    cwd parents key ret
  have source : ∃ d, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig
      (ExecTickS w e sig) (t+d) l c (SourceEnd w e i a) := by
    apply CopyGuard.Caller.bindVariable
      (run.map (Q := ExecTickS w e sig) fun _ _ _ _ _ hit =>
        hit.elim (fun call => .inr (.inr (.inr call))) Or.inl)
    intro _ _ out
    obtain ⟨d,tail⟩ := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.toValidateS
      hw he handler slot route out
    exact ⟨d,CopyGuard.Caller.PlanCost.weaken tail fun result => ⟨u,route,before,slot,result⟩⟩
  obtain ⟨d,body⟩ := source
  suffices ∃ m, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (PreCheckS i w e sig)
      (t+d+m) l c (PreResult w e i a) by
    obtain ⟨m,checked⟩ := this
    exact ⟨_,PreCheckS.onTrace checked hw hm actual cov active⟩
  apply CopyGuard.Caller.bindVariable (body.history.map (Q := PreCheckS i w e sig)
    fun _ _ _ _ _ hit => Or.inl hit)
  rintro q y ⟨steps,_,v,rt,tabs,other,pick,dma,x,same,stable,refused|next⟩
  · obtain ⟨val,fail,nb,kept⟩ := refused
    exact ⟨0,.here ⟨v,rt,tabs,other,pick,dma,.inl ⟨x,val,same,fail,nb,kept⟩⟩⟩
  · obtain ⟨p,r,small,ne,entry,args,_,kept⟩ := next
    have full := validatorPool hw atDispatch.1.pool
      ((front.trans steps).map fun _ _ _ _ _ hit => hit.old) stable init
    obtain ⟨srcOk,size⟩ := validatorSource hw tabs full kept small ne entry
    have plan := runValidateU (k := q) (sig := sig) (PreCheckS.memory hw hm steps) he rt other
      pick dma same stable small ne entry args kept srcOk size
    exact ⟨_,plan.weaken fun out => ⟨v,rt,tabs,other,out⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
