import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessForkReplay
import Kernel.Proofs.FamilyVmMapLoggedVm

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open SlotModel.SysTransition (IssuedCall ForkNM OutsideFork)
open SlotModel.ProcessRun.Family (ForkRunL FStep exhaustedFrame exhaustedPost forkResponse
  copyCapability forker_ne_zero refusedCopyReady forkSuccessReady)
open SlotModel.ProcessRun.Orphan (identity_state)
open SlotModel.Schedule (stateWord)
open NetRun.DenialVisit
open ProcessFiles
open ProcessView.Files (Applied)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p row : Fin 16} {j n t l : Nat} {ip r : Addr}

private def BeforeLanding (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j l : Nat) (row : Fin 16) : Prop :=
  ∃ m, ∃ x : PlatformState, j < m ∧ m ≤ l ∧ ProcessSwitch.Approach w e sig b m x ∧
    stateWord x.cpu.external 1 = 1 ∧ Exclusive x row

private theorem deniedFork (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (app : Applied (traceWith e sig b) j t) (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (pre : Span e sig (ForkRunL w e sig b p) (j+1) (traceWith e sig b (j+1)) t (traceWith e sig b t))
    (out : ForkRefusedAt w e sig b j p ip r t (traceWith e sig b t))
    (err : r = 0xffffffffffffffff ∨ r = 0xfffffffffffffff5)
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b j) row) : BeforeLanding w e sig b j l row := by
  have cov := (pre.traced rfl call.covered).1
  obtain ⟨m,y,_,bound,len,pids,q,cond,_⟩ :=
    KeyHandoff.before_user (out.reply err call.env).toPrefix rfl cov
      (fun s => s.1.1.1.request.kernel.priv.1) le user
  have hb := ent.here.boot
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call hb ent.src.user chk ent.src.registered pids
  have peers := SlotModel.SysTransition.History.queuedPeer ent.src.peers q
  have order := app.order
  have post : RunGuardCold.AnswerPost w e sig b j p (traceWith e sig b t).cpu.GPR[0] 14 m y :=
    ⟨pids,by omega,q,cond,
      ⟨roles,ch,files,bal,ends,tables,q.selected.memory,svc.finish (q.counters call),
       ProcessDescriptors.Fixed.pidRegistry call pids ent.src.user.system.fixed⟩,
      svc.registration,peers⟩
  have ready := RunGuardCold.refusedReady ent.here ent.src call (by decide) post
  refine ⟨m,y,by omega,bound,ProcessSwitch.approachAnswer ready,
    (workerGuard q.answer.guards).trans run,old.tables ?_⟩
  exact q.frame.mono fun _ hp => ⟨hp.records.input,hp.call p⟩

private theorem exhaustedFork (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (app : Applied (traceWith e sig b) j t) (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (path : Span e sig (ForkRunL w e sig b p) (j+1) (traceWith e sig b (j+1)) t (traceWith e sig b t))
    (out : ForkExhaustedAt w e sig b j p ip t (traceWith e sig b t))
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b j) row) : BeforeLanding w e sig b j l row := by
  obtain ⟨h,x,⟨⟨k,a,pre,src,head⟩,fa⟩,scan,sel,kd,dd,mx,z,ret,mt⟩ := out
  have cov := (path.traced rfl call.covered).1
  obtain ⟨m,y,tail,bound,len,ex⟩ :=
    KeyHandoff.before_user (exhaustedReply fa.entry ret sel mt kd dd mx call.env).toPrefix
      rfl cov (fun s => s.1.1.1.request.kernel.priv.1) le user
  have order := app.order
  have scanEnd := scan.trans ((SlotModel.SysTransition.Driver.Framed.Step.path tail).map
    (Q := FStep w e sig) fun _ _ _ _ _ hit => .inl hit)
  obtain ⟨post,res⟩ := exhaustedPost (cost := 14) ent.src call pre src head fa scanEnd ex (by omega)
  have ready := RunGuardCold.Altered.Pick.ready
    ⟨ent.here,ent.src,(ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1,call,post⟩
    (by decide) res
  have fr := exhaustedFrame fa ex
  exact ⟨m,y,by omega,bound,ProcessSwitch.approachAnswer ready,
    (workerGuard (OutsideFork.guards fr)).trans run,old.tables (OutsideFork.tables fr)⟩

private theorem forkLanding (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (app : Applied (traceWith e sig b) j t) (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (visit : ForkVisitAt w e sig b j p ip t (traceWith e sig b t))
    (other : p ≠ 1) (active : Transport.live ProcessRun.lm (traceWith e sig b j) 1)
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b j) row) (applied : Exclusive (traceWith e sig b t) row) :
    BeforeLanding w e sig b j l row := by
  rcases visit with ⟨path,out | out | out⟩ | ⟨k,f,path,h,x,c,src,lo,mem,kd,dd,z,point,res⟩
  · exact deniedFork ent call app le user path out (.inl rfl) run old
  · exact deniedFork ent call app le user path out (.inr rfl) run old
  · exact exhaustedFork ent call app le user path out run old
  obtain ⟨cv,actual,_⟩ := path.traced rfl call.covered
  have hw := ent.here.boot.1
  rcases res with ⟨ok,span,post⟩ | ⟨bad,span,post⟩
  · have cov := (span.traced actual cv).1
    obtain ⟨m,y,tail,tm,bound,_,sel,dma,_,data,live,_,stages⟩ :=
      forkResponse call.env src span mem kd dd point (post.reply ok) rfl cov le user
    obtain ⟨u,a,pre,enter,head⟩ := src.entry.1
    obtain ⟨r,d0,scan,prep⟩ := src.route
    have pn := forker_ne_zero enter.origin.roles (.inl enter.origin.runnable) (copyCapability src)
    have all := span.trans (tail.map fun _ _ _ _ _ hit => hit.chosen hw _)
    have entry := (forkService ent).backedVisit.forgetBacking
    have dormant := entry.prior.2.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
    obtain ⟨ready,_,_,_,_⟩ := forkSuccessReady ent.here ent.src ent.log call dormant
      ⟨u,a,r,d0,pre,enter,head,scan,prep⟩ src.entry.2 src.frame pn src.free src.selected src.data
      src.mx src.copy src.resources ok src.words all (Nat.lt_trans lo tm) sel dma data live (stages post)
    have survived := (forkLivePeers ent call src live 1 (Ne.symm other) active).1
    have same : stateWord y.cpu.external 1 = stateWord (traceWith e sig b j).cpu.external 1 :=
      identity_state (t := 1) (survived.mono fun _ hp => .inr hp)
    have files := tail.fold (fun _ a => Frame Registry.fileBytes (traceWith e sig b t).cpu.external
        a.cpu.external) (Frame.refl _) fun _ _ _ _ old _ hit => old.trans
      (SlotModel.Selected.traceFrame hit.1.1.1 hit.2.2.2.2.2.2.1
        fun _ h => Direct.Inputs.stable hw (Registry.PC.Journal.kept_input (.inr h)))
    exact ⟨m,y,Nat.lt_trans app.order tm,bound,ProcessSwitch.approachAnswer ready,
      same.trans run,(PreservedTables.files files).2 row applied⟩
  have cov := (span.traced actual cv).1
  obtain ⟨m,y,tail,tm,bound,_,sel,dma,_,data,live,_,_⟩ :=
    forkResponse call.env src (span.map fun _ _ _ _ _ hit => hit.chosen hw _)
      mem kd dd point post rfl cov le user
  obtain ⟨ready,fr,_⟩ := refusedCopyReady ent call src (span.trans tail)
    (Nat.lt_trans lo tm) sel dma data live bad
  exact ⟨m,y,Nat.lt_trans app.order tm,bound,ProcessSwitch.approachAnswer ready,
    (workerGuard (ForkNM.guards fr)).trans run,old.tables (forkSourceTables fr)⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
open ProcessFiles

theorem Exclusive.forkVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d) (other : p ≠ 1)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 22)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  obtain ⟨t,le,app,visit⟩ := atResult issued.covered
    (forkVisitPlan ent issued (BitVec.eq_of_toNat_eq (by rw [← pre]; exact nr)))
    (fun _ _ hit => hit.outcome.status) lt (.inl stop)
  have ct := cov.mono le
  have applied := Exclusive.forkApplied hb ct call nr (physicalApplied sim ct app) other old
  have active := live d (Nat.le_refl _) (Nat.le_of_lt lt)
  rw [pre] at run active old
  rw [sim.state ct] at applied
  obtain ⟨m,x,lo,hi,step,ready,held⟩ :=
    forkLanding ent issued app le stop visit other active run old applied
  exact Exclusive.throughApproach keep step ready lo hi cov user gap live held

end Kernel.Proofs.Direct.ChildCreate
