import Kernel.Proofs.ProcessFilesDomainRmdir
import Kernel.Proofs.ProcessFileBlocksForkRow
import Kernel.Proofs.ProcessFilesForkComplete

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Direct.ProcessRun (fieldAddr)
open SlotModel.ProcessRun (pidFull)
open SlotModel.ProcessRun.Family (ForkWithTrapWords ChosenStages forkChosenLocal
  CopyHandoff successTameStages forkSuccessReady)
open SlotModel.SysTransition (ForkNM SuccNM)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

theorem forkSaved {P : Ram → Prop} (save : ReplyFrame P)
    (failed : ∀ {i m n}, Frame (ForkNM i) m n → P m → P n)
    (success : ∀ {w e sig b k i h x c} {f d : PlatformState},
      PhysicalEntry LiveQueueVisits w e sig b k i → ForkWithTrapWords w e sig b k i h x →
      memLoad x.cpu.external (fieldAddr c 688) 32 = 0 →
      Frame (ForkNM i) (traceWith e sig b k).cpu.external f.cpu.external →
      memLoad f.cpu.external (fieldAddr c 688) 32 = 0 →
      ChosenStages w (view x).regs i c (view f) (view d) →
      Frame (SuccNM i c) (traceWith e sig b k).cpu.external d.cpu.external →
      P (traceWith e sig b k).cpu.external → P d.cpu.external)
    (schedule : AfterAnswer P) : CallRow P (fun nr => nr = 22) := by
  intro w e sig b k i n ip l ent call nr cov next old
  have ax : regRax (traceWith e sig b k).cpu = 22 := BitVec.eq_of_toNat_eq nr
  by_cases closed : ProcessRun.field (traceWith e sig b k) i ProcessRun.lm.procCanForkOff = 0
  · exact readReply save schedule ent call cov next old (m := 201) (r := 0xffffffffffffffff)
      (by decide) fun src => SlotModel.ProcessRun.ForkFramed.forkDeniedAnswer src.origin ax closed
  by_cases full : pidFull (traceWith e sig b k).cpu.external
  · refine readReply save schedule ent call cov next old (m := 203)
      (r := 0xfffffffffffffff5) (by decide) ?_
    intro j a src
    refine SlotModel.ProcessRun.ForkFramed.forkFullAnswer src.origin ax closed ?_
    unfold pidFull at full ⊢
    have same : memLoad (view a).ram 0x20d1f4 32 =
        memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
      src.frame.load (n := 32) (by direct_bounds)
    rw [same]
    exact full
  have bound : Direct.LoaderBoundary.PidBound (traceWith e sig b k).cpu.external := by
    have same : memLoad (traceWith e sig b (k+1)).cpu.external 0x20d1f4 32 =
        memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
      ent.log.frame.load (n := 32) ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        left
        change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
        omega⟩
    have atNext := ent.pid.bound
    unfold Direct.LoaderBoundary.PidBound at atNext ⊢
    rw [same] at atNext
    exact atNext
  obtain ⟨_,_,plan⟩ := forkChosenLocal ent.here ent.src ent.log call ax closed full bound
  have guarded := plan.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ edge tick =>
    (NetRun.DenialVisit.ForkRunL.checked call.env ent.here.boot.1 edge tick).2
  obtain ⟨t,f,lo,hi,_,act,route⟩ :=
    ProcessSwitch.byUser guarded (fun tick => tick.priv) rfl ent.here.covered next.order next.user
  rcases route with ⟨ready,_,fr⟩ | ⟨ready,_,fr⟩ | hand
  · refine schedule ent ready cov next (by omega) hi (failed (i := i) (fr.mono ?_) old)
    intro q hq
    refine ⟨hq.1,hq.2.1,?_⟩
    intro hit
    apply hq.2.2
    left
    unfold Window at hit ⊢
    omega
  · exact schedule ent ready cov next (by omega) hi (failed fr old)
  have dormant := ent.prior.2.1.1.1.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
  obtain ⟨k',a,h,x,l0,d0,pre,src,hspan,fa,sspan,pspan,userF,c,diff,big,free,selF,kF,dF,mxF,dmaF,
    memF,copy,fres,ok,savedF⟩ := hand
  have pn : i ≠ 0 := CopyHandoff.caller_ne_zero ⟨k',a,h,x,l0,d0,pre,src,hspan,fa,sspan,pspan,userF,
    c,diff,big,free,selF,kF,dF,mxF,dmaF,memF,copy,fres,ok⟩
  have dz : c ≠ 0 := fun eq => by rw [eq] at big; exact absurd big (by decide)
  obtain ⟨cost,sz,staged⟩ := successTameStages (k := t) (model := b) (sig := sig)
    call.env selF dmaF copy fa.entry.bx fa.entry.r15 fres.ret fres.run dz memF ok
  obtain ⟨u,d,_,le,_,_,cspan,after,_,sel,dma,_,dd,_,live,_,stages⟩ :=
    ProcessSwitch.byUser staged (fun tick => tick.cpu.priv) act (cov.mono hi) hi next.user
  obtain ⟨ready,_,_,fr,_⟩ := forkSuccessReady ent.here ent.src ent.log call dormant
    ⟨k',a,l0,d0,pre,src,hspan,sspan,pspan⟩ fa userF pn free selF dF mxF copy fres ok savedF
    cspan (by omega) sel dma dd live stages
  exact schedule ent ready cov next (by omega) le
    (success (f := f) (d := d) ent fa free userF copy.pre.free stages fr old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
