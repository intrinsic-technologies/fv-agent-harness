import Kernel.Proofs.ProcessSwitchImageWaitPlan
import Kernel.Proofs.SysTransitionParkGuarded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.WaitImage
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry PhysicalTick LiveQueueVisits VisitInvariant AtCut)
open SlotModel.SysTransition (IssuedCall PollTickX CodeCheck physUpdate waitRaw waitRoles
  slotStores_nic spanBacked edgeAccess SlotEdge)
open SlotModel.Borrow.Poll (pollJ PollExit Stage)
open SlotModel.FsRun.FamilyFiles.FstatVisit (entryPlanKeep)
open RunGuardCold.Fresh.VisitWait (AtHandler BodyTick BodyPost requestThrough)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i : Fin 16} {j l n nr : Nat} {ip : Addr} {C : Prop} {R : Resume.Post}

theorem liftWait (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (cut : AtCut VisitInvariant w e sig b j l h) (atH : AtHandler w e sig b l i h)
    (req : i = 0 → Transport.request ProcessRun.lm pin (traceWith e sig b) j l nr)
    (path : Resume.PlanCost e sig (BodyTick w e sig b C i) n l h R) :
    Resume.PlanCost e sig (fun t x y o => PhysicalTick VisitInvariant w e sig b t x y o ∧
      BodyTick w e sig b C i t x y o) n l h R := by
  have hb := cut.boot
  have actual := cut.actual
  subst h
  have vi := cut.extra ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩
  refine NetRun.DenialVisit.guardedUpdatePlanKeep hb cut.covered atH.dev atH.reg cut.balance
    vi.calibrated cut.held path (fun _ hit => ⟨hit.checked.2.strong,hit.paired.1.tick.2.2.2.2.1⟩) ?_
  intro t _ span edge hit
  refine physUpdate hb edge (waitRaw hit.raw) hit.paired.1.tick (slotStores_nic hb.1) ?_
    (waitRoles hb edge hit.checked)
  by_cases zero : i = 0
  · exact .request (requestThrough hb.1 cut.covered (req zero) span)
  have present := spanBacked (fun h => (CodeCheck.control h.raw).1) span atH.back
  exact edgeAccess (CodeCheck.control hit.raw).1.priv.1
    (SlotEdge.protected hb rfl edge hit.slot zero present)

theorem waitPlan (start : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 24) :
    Plan w e sig b j i (j+1) (traceWith e sig b (j+1)) := by
  have entry := handlerEntry start
  obtain ⟨_,first⟩ := entryPlanKeep entry call (cost := 185) fun o =>
    RunGuardCold.Fresh.VisitWait.routedWait4 o nr
  refine extend first (fun hit => ⟨hit.1.priv,.inr (.inl hit.2)⟩) ?_
  rintro u h sp len ⟨req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have span := sp.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
  have cut := entry.cut span
  have peers := dispatch start call pre ent hist fresh hd mt
  have hd24 : SlotModel.SysTransition.Handler y 24 0x200cae x := by
    rw [nr] at hd
    exact hd
  have atH := RunGuardCold.Fresh.VisitWait.handler entry call pre ent hist rd kc kp fresh hd24 mt
  have body : ∃ C m, 0 < m ∧ Resume.PlanCost e sig (BodyTick w e sig b C i) m u h
      (BodyPost w e i h) := by
    by_cases zero : i = 0
    · refine ⟨False,atH.service zero hm ?_⟩
      intro v act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    exact ⟨True,atH.other zero hm⟩
  obtain ⟨C,m,pos,steps⟩ := body
  have full := liftWait entry cut atH req steps
  refine extend full (fun hit => ⟨hit.1.priv,.inr (.inr (.inl ⟨C,hit.2⟩))⟩) ?_
  intro t c mid long post
  have path := mid.map (Q := BodyTick w e sig b C i) fun _ _ _ _ _ hit => hit.2
  have stop := entry.cut (span.trans (mid.map fun _ _ _ _ _ hit => hit.1))
  have copy := RunGuardCold.Fresh.VisitWait.atReply entry call nr pre ent hist rd kc kp dk
    fresh hd24 mt atH cut stop path (by omega) post
  have kept := peers.trans (waitBody cut.boot.1 path post)
  rcases copy.2 with ⟨ready,_⟩ | ⟨_,_,ans⟩
  · exact park ready kept
  obtain ⟨_,stride⟩ := waitStored call ent fresh hd24 mt post.1.2
  obtain ⟨v,_,env,rep,top,run,value,rdC,kcC,out⟩ := ans
  have same := RunGuardCold.Fresh.VisitWait.stride_injective (rep.stride.symm.trans stride)
  subst v
  exact answer cut.boot.1 env kept rep top run value rdC kcC (fun post => (out post).1)

theorem pollPlan (start : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 30) :
    Plan w e sig b j i (j+1) (traceWith e sig b (j+1)) := by
  have entry := handlerEntry start
  obtain ⟨_,first⟩ := entryPlanKeep entry call (cost := 183) fun o =>
    RunGuardCold.Fresh.VisitPoll.routedPoll o nr
  refine extend first (fun hit => ⟨hit.1.priv,.inr (.inl hit.2)⟩) ?_
  rintro u h sp len ⟨_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have span := sp.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ s => s.1
  have cut := entry.cut span
  have peers := dispatch start call pre ent hist fresh hd mt
  rw [nr] at hd
  have prepared := RunGuardCold.Fresh.VisitPoll.prepare entry.src call cut hm pre ent hist rd kc kp
    fresh hd mt
  have body : ∃ m, Resume.PlanCost e sig (PollTickX w e sig b (pollJ i)) m u h
      (Stage w e h (PollExit i 0x123ff18 0x200cae (HighCert.mask w (view h)))) := by
    by_cases zero : i = 0
    · subst i
      exact RunGuardCold.Fresh.VisitPoll.serviceBody (sig := sig) (l := u) b call.env cut.boot.1 prepared
    obtain ⟨m,steps⟩ := RunGuardCold.Fresh.VisitPoll.nonzeroBody (sig := sig) (l := u)
      b call.env cut.boot.1 prepared zero
    exact ⟨m,steps.map fun _ _ _ _ _ hit => hit.drop⟩
  obtain ⟨m,steps⟩ := body
  refine extend steps (fun hit => ⟨hit.1.1.2.2.2.2.1.priv,.inr (.inr (.inr hit))⟩) ?_
  intro t c path more stage
  have kept := peers.trans (pollBody cut.boot.1 kc path stage)
  have rp := RunGuardCold.Fresh.VisitPoll.replyOf entry.src call pre ent hist rd kc kp dk fresh hd mt
    path stage
  have long : j+1+1 ≤ t := by omega
  by_cases block : (view c).regs[0] = KernelObjects.Dispatch.kBlock
  · have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
    have ready := rp.blocked entry.here entry.src chk call (cost := 1) (by decide) long
      (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide) block
    exact park ready kept
  exact answer cut.boot.1 call.env kept rp.reply rp.top rp.state block rp.ready rp.kernel
    (fun post => (RunGuardCold.Fresh.VisitPoll.answerStop entry call nr rp
      (cost := 1) (by decide) long post).1)

theorem plan (start : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (num : ProcessView.nr (traceWith e sig b) j = 24 ∨ ProcessView.nr (traceWith e sig b) j = 30) :
    Plan w e sig b j i (j+1) (traceWith e sig b (j+1)) := by
  rcases num with h | h
  · exact waitPlan start call (BitVec.eq_of_toNat_eq h)
  exact pollPlan start call (BitVec.eq_of_toNat_eq h)

end Kernel.Proofs.Direct.ProcessSwitch.WaitImage

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false
set_option maxRecDepth 8192

theorem waitImages : WaitImages := by
  intro w e sig b j i n ip d v entry call num ne lt _ user live
  obtain ⟨_,path⟩ := WaitImage.plan entry call num
  obtain ⟨l,c,lo,hi,_,actual,app,peers,off,_⟩ :=
    byUser path (fun hit => hit.1) rfl entry.here.covered lt user
  subst c
  obtain ⟨words,mem,fx⟩ := peers v ne (live l (by omega) hi)
  exact ImageCut.ofApproach (by omega : j < l) hi app (words.mono fun _ hp => hp.held)
    mem fx (off v ne)

end Kernel.Proofs.Direct.ProcessSwitch
