import Kernel.Proofs.AssemblyExecVectors
import Kernel.Proofs.AssemblyExecFramedLookup
import Kernel.Proofs.AssemblyExecValidation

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

theorem toValidateS (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (handler : KernelHandler w e sig) (slot : i ≠ 0)
    (route : ExecRoute i (view a) u) (out : LookupOut w e i u.regs u.ram k c) :
    ∃ cost, Resume.PlanCost e sig (ExecTickS w e sig) cost k c (ValidateEntry w e i u) := by
  obtain ⟨sel,back,y,mt,stable,branch⟩ := out
  rcases branch with bad | ⟨n,r,small,other,h,inode,kept,saved,cm,pr⟩
  · exact ⟨0,.here ⟨sel,back,y,mt,stable,.inl bad⟩⟩
  obtain ⟨caller,ret⟩ := routeCaller route
  obtain ⟨t,run⟩ := vectorBridgeS (k := k) hw he handler slot caller ret sel back mt stable
    small other h inode kept saved cm pr
  suffices ∃ d, Resume.PlanCost e sig (ExecTickS w e sig) (t+d) k c (ValidateEntry w e i u) by
    obtain ⟨d,plan⟩ := this
    exact ⟨t+d,plan⟩
  apply RunGuardCold.Cost.bindVariable run
  rintro l v ⟨next,dma,z,mz,sz,bad | ⟨m,lo,ne,source,ino,args,save,fr⟩⟩
  · exact ⟨0,.here ⟨next,dma,z,mz,sz,.inl bad⟩⟩
  refine ⟨10,(SlotModel.HighCert.sourceStageS (j := l) he next dma source ino lo mz sz).weaken ?_⟩
  rintro _ _ ⟨ss,dd,z',entry,match',stable'⟩
  exact ⟨ss,dd,z',match',stable',.inr ⟨n,m,lo,ne,entry,args,save,fr⟩⟩

theorem dispatchSourcePlanS (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : SysTransition.IssuedCall w e sig b j i n ip)
    (mem : restricted w (traceWith e sig b (j+1)).cpu.external)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (nr : regRax (traceWith e sig b j).cpu = 23) (cap : ¬ ExecClosed i (traceWith e sig b) j) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecTickS w e sig) cost k a
      (SourceEnd w e i a) := by
  have hw := ent.selected.ready.world
  have res := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have dma := (BootLayout.resourcePidSpan hw res.1 res.2 pre).2
  have first := resolveStartPlanS he ent dma nr cap
  suffices ∃ t, Resume.PlanCost e sig (ExecTickS w e sig) (210+t) k a
      (SourceEnd w e i a) by
    obtain ⟨t,path⟩ := this
    exact ⟨210+t,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable (first.history.map (Q := ExecTickS w e sig)
    fun _ _ _ _ _ hit => Or.inl hit)
  rintro l c ⟨path,_,sel,back,u,z,route,caller,ret,start,mt,_⟩
  have before := handlerTables src ent route start mt sel
  have ticks : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (j+1)
      (traceWith e sig b (j+1)) l c :=
    (pre.map fun _ _ _ _ _ hit => .inl hit).trans (path.map fun _ _ _ _ _ hit => .inl (.inr hit.1.1.1))
  have hm : restricted w c.cpu.external :=
    ticks.fold (fun _ d => restricted w d.cpu.external) mem
      fun _ _ _ _ prev _ hit =>
        prev.frame ((hit.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨cm,slot,cwd,parents,key⟩ := lookupInputs src ent cap route start mt sel
  obtain ⟨t,_,run⟩ := lookupPlanS (k := l) he handler sel back hm start mt caller cm slot
    cwd parents key ret
  suffices ∃ d, Resume.PlanCost e sig (ExecTickS w e sig) (t+d) l c (SourceEnd w e i a) by
    obtain ⟨d,plan⟩ := this
    exact ⟨t+d,plan⟩
  apply RunGuardCold.Cost.bindVariable
    (run.map (Q := ExecTickS w e sig) fun _ _ _ _ _ hit => hit.elim (fun call => .inr (.inr (.inr call))) Or.inl)
  intro _ _ out
  obtain ⟨d,tail⟩ := toValidateS hw he handler slot route out
  exact ⟨d,tail.weaken fun result => ⟨u,route,before,slot,result⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
