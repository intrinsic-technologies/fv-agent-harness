import Kernel.Proofs.ProcessFilePoolForkEndpoint
import Kernel.Proofs.ProcessFilePoolForkTrace
import Kernel.Proofs.ProcessFilePoolPlan
import Kernel.Proofs.ProcessFilesForkSource
import Kernel.Proofs.ProcessOutsideFork
import Kernel.Proofs.ProcessSwitchBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.OutsideForkChosen.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (forkChosenLocal)
open SlotModel.ProcessRun.Family (CopyHandoff forkSuccessReady)
open SlotModel.ProcessRun.Family.Pool (successTameStages)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option pp.structureInstances false

theorem forkRow (schedule : AnswerSchedule) : Row (fun r => r = 22) := by
  unfold Row
  dsimp only
  intro w e sig b k i n ip l ent call acc cov part _ fd desc inode held
  have nr : regRax (traceWith e sig b k).cpu = 22 := BitVec.eq_of_toNat_eq acc
  by_cases closed : ProcessRun.field (traceWith e sig b k) i ProcessRun.lm.procCanForkOff = 0
  · exact fromPlan schedule ent cov part (ProcessOutside.answerPlan (r := 0xffffffffffffffff) (cost := 201) ent call
      (by decide) fun src => ProcessOutside.Fork.Route.forkDeniedAnswer src nr closed) held
  by_cases full : SlotModel.ProcessRun.pidFull (traceWith e sig b k).cpu.external
  · exact fromPlan schedule ent cov part (ProcessOutside.Fork.full ent call nr closed full) held
  have bound : Direct.LoaderBoundary.PidBound (traceWith e sig b k).cpu.external := by
    have same : memLoad (traceWith e sig b (k+1)).cpu.external 0x20d1f4 32 =
        memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
      ent.log.frame.load (n := 32) ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        left
        change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
        omega⟩
    have next := ent.pid.bound
    unfold Direct.LoaderBoundary.PidBound at next ⊢
    rw [same] at next
    exact next
  have dormant := ent.prior.2.1.1.1.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
  obtain ⟨_,_,scan⟩ := forkChosenLocal ent.here ent.src ent.log call nr closed full bound

  have guarded := Resume.PlanCost.map scan (Q := fun t a d o => a.cpu.CPL = 0 ∧ Fork.Step t a d o)
    fun _ _ _ _ edge tick =>
      ⟨(NetRun.DenialVisit.ForkRunL.checked call.env ent.here.boot.1 edge tick.1).2.priv,
        Fork.ofRun ent.here.boot.1 edge tick.1 tick.2⟩
  obtain ⟨t,f,lo,hi,path,act,route⟩ :=
    ProcessSwitch.byUser guarded (fun tick => tick.1) rfl ent.here.covered part.order part.user
  have first : Keeps (traceWith e sig b) (k+1) t :=
    Fork.keeps (path.map fun _ _ _ _ _ step => step.2) rfl ent.here.covered
  have done : Assembly.Slice.AnswerStop w e sig b k i t f →
      Keeps (traceWith e sig b) (k+1) l := by
    intro stop
    exact first.trans (schedule ent stop act cov (by omega) hi
      (fun r low high => part.quiet r (by omega) high) part.user
      (fun r low high => part.live r (by omega) high)) (by omega)
  rcases route with ⟨ready,_,_⟩ | ⟨ready,_,_⟩ | hand
  · exact done ⟨_,ready⟩ held
  · exact done ⟨_,ready⟩ held
  obtain ⟨k',a,h,x,l0,d0,pre,src,hspan,fa,sspan,pspan,userF,c,diff,big,free,selF,kF,dF,mxF,dmaF,
    memF,copy,fres,ok,savedF⟩ := hand
  have pn : i ≠ 0 := CopyHandoff.caller_ne_zero ⟨k',a,h,x,l0,d0,pre,src,hspan,fa,sspan,pspan,userF,
    c,diff,big,free,selF,kF,dF,mxF,dmaF,memF,copy,fres,ok⟩
  have dz : c ≠ 0 := fun eq => by rw [eq] at big; exact absurd big (by decide)

  have peer : c ≠ 1 := fun eq => by rw [eq] at big; exact absurd big (by decide)
  have bal := (ent.src.resources.tables.of_present (ProcessFiles.forkSourceTables userF) selF.ready.present).balanced
  obtain ⟨cost,sz,staged⟩ := successTameStages (k := t) (model := b) (sig := sig)
    call.env selF dmaF copy fa.entry.bx fa.entry.r15 fres.ret fres.run dz memF ok peer bal
  obtain ⟨u,d,late,le,steps,actual,cspan,after,_,sel,dma,_,dd,_,live,_,stages⟩ :=
    ProcessSwitch.byUser staged (fun tick => tick.1.cpu.priv) act (cov.mono hi) hi part.user
  have body : Keeps (traceWith e sig b) t u :=
    Fork.keeps (steps.map fun _ _ _ _ edge hit => Fork.ofEdge edge hit.2.1 hit.2.2) act (cov.mono hi)
  obtain ⟨ready,_,_,_,_⟩ := forkSuccessReady ent.here ent.src ent.log call dormant
    ⟨k',a,l0,d0,pre,src,hspan,sspan,pspan⟩ fa userF pn free selF dF mxF copy fres ok savedF
    cspan (by omega) sel dma dd live stages
  have tail : Keeps (traceWith e sig b) u l := schedule ent ⟨_,ready⟩ actual cov (by omega) le
    (fun r low high => part.quiet r (by omega) high) part.user
    (fun r low high => part.live r (by omega) high)
  exact first.trans (body.trans tail (by omega)) (by omega) held

end Kernel.Proofs.Direct.ProcessFilePool
