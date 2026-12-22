import Kernel.Proofs.ProcessSwitchImage
import Kernel.Proofs.ProcessSwitchSimple
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.ProcessForkReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits ordinaryCallPlan debugProtection)
open SlotModel.SysTransition (IssuedCall PidStep AnswerWords OutsideCall)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (FreshKeepW)
open Assembly.Slice (UserResources Refused)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k l m n cost : Nat} {i : Fin 16} {ip r : Addr}

theorem pidPeerReads {v : Fin 16} {d : PlatformState}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (ne : v ≠ i)
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k d)
    (fr : Frame (SlotModel.Schedule.HeldBytes v) (traceWith e sig b j).cpu.external
      d.cpu.external) :
    Frame (UserState.Reads v) (traceWith e sig b j).cpu.external d.cpu.external := by
  have first := entry.log.peerReads ne
  rintro p (slot | page | desc)
  · refine path.fold
      (fun _ z => peek z.cpu.external p = peek (traceWith e sig b j).cpu.external p)
      (first p (.inl slot)) ?_
    intro u a c o prev edge hit
    rcases hit.dispatch with db | kern
    · exact (SlotModel.ProcessRun.debug_slots db v p slot).trans prev
    have step : SlotModel.ExitStep w e sig v 0 u a c o := .inl kern
    exact (step.slot entry.here.boot.1 v p slot).trans prev
  · exact fr p (.inl page.1)
  exact path.fold
    (fun _ z => peek z.cpu.external p = peek (traceWith e sig b j).cpu.external p)
    (first p (.inr (.inr desc))) fun _ _ _ _ prev _ hit =>
      (hit.dispatch.descriptors.fields p desc).trans prev

open SlotModel.Schedule (owner)
open SlotModel.SysTransition (slotWord)
open RunGuardCold (ParkFacts ParkedCaller)

omit [Kernel.Proofs.NetworkConfig] in
theorem emptyOwner {x : PlatformState} (h : owner x.cpu.external = 0xffffffff) :
    owner x.cpu.external ≠ slotWord (some i) := by
  rw [h]
  exact (by decide +kernel : ∀ t : Fin 16, 0xffffffff ≠ slotWord (some t)) i

omit [Kernel.Proofs.NetworkConfig] in
private theorem otherOwner {v : Fin 16} {x : PlatformState}
    (h : owner x.cpu.external = slotWord (some i)) (ne : v ≠ i) :
    owner x.cpu.external ≠ slotWord (some v) := by
  intro eq
  have same := congrArg BitVec.toNat (eq.symm.trans h)
  simp only [slotWord,BitVec.toNat_ofNat] at same
  exact ne (Fin.ext (by omega))

theorem peerOwner {x : PlatformState} {u : Option (Fin 16)} {ret : Addr} {flag : Bool}
    (p : ParkFacts w e sig b u ret flag k x) (ne : u ≠ some i) :
    owner x.cpu.external ≠ slotWord (some i) := by
  rcases p.owned with own | ⟨empty,_⟩
  · cases u with
    | none => exact emptyOwner own
    | some v => exact otherOwner own (fun e => ne (congrArg some e.symm))
  exact emptyOwner empty

theorem answerOwner {v : Fin 16} {x : PlatformState}
    (ready : AnswerReady w e sig b (UserResources w) i r k x) (ne : v ≠ i) :
    owner x.cpu.external ≠ slotWord (some v) :=
  otherOwner ready.waitingScan.owner ne

theorem parkedOwner {v : Fin 16} {x : PlatformState}
    (parked : ParkedCaller w e sig b i k x) (ne : v ≠ i) :
    owner x.cpu.external ≠ slotWord (some v) :=
  otherOwner parked.scan.owner ne

theorem ImageCut.ofApproach {v : Fin 16} {d : PlatformState}
    (jk : j < k) (kl : k ≤ l) (app : Approach w e sig b k d)
    (fr : Frame (IssueBytes v) (traceWith e sig b j).cpu.external d.cpu.external)
    (mem : Frame (UserState.Reads v) (traceWith e sig b j).cpu.external d.cpu.external)
    (fx : Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external d.cpu.external)
    (off : owner d.cpu.external ≠ slotWord (some v)) :
    ImageCut w e sig b v j l := by
  obtain ⟨u,ret,facts,rest⟩ := app
  refine ⟨k,jk,kl,?_⟩
  rw [facts.actual]
  exact ⟨⟨u,ret,facts,rest⟩,fr,mem,fx,off⟩

theorem ImageCut.ofAnswer {v : Fin 16} {d : PlatformState}
    (jk : j < k) (kl : k ≤ l) (ans : AnswerReady w e sig b (UserResources w) i r k d)
    (fr : Frame (IssueBytes v) (traceWith e sig b j).cpu.external d.cpu.external)
    (mem : Frame (UserState.Reads v) (traceWith e sig b j).cpu.external d.cpu.external)
    (ne : v ≠ i)
    (fx : Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external d.cpu.external) :
    ImageCut w e sig b v j l :=
  ImageCut.ofApproach jk kl (approachAnswer ans) fr mem fx (answerOwner ans ne)

theorem framedImage {v : Fin 16} (ne : v ≠ i) (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (SlotModel.SysTransition.Driver.Framed.Prefix w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (fun t d =>
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) t d ∧
        j+1+cost ≤ t ∧ ∃ k a,
          SlotModel.SysTransition.History.Scheduled w e sig b j i ip k a m r t d))
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ImageCut w e sig b v j l := by
  have phys := ordinaryCallPlan (handlerEntry entry) (debugProtection entry.here.boot)
    plan fun s => .inl s
  obtain ⟨t,d,jt,tl,_,_,path,lo,k,a,out⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
  have ready : AnswerReady w e sig b (UserResources w) i r t d :=
    RunGuardCold.refusedReady p src call pos
    ⟨path,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
      svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers out.queued⟩
  have outer : Frame (fun q => OutsideCall i q ∧ Inputs q) (traceWith e sig b j).cpu.external
      d.cpu.external := fun q hq => (out.frame q hq).trans (out.entry.frame q hq.2)
  have fresh : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
    outer.mono fun _ hp => ⟨hp.1.2.1,hp.1.1⟩
  have held := FreshKeepW.held fresh ne
  exact ImageCut.ofAnswer (by omega) tl ready (held.mono fun _ hp => hp.held)
    (pidPeerReads entry ne path held) ne (FreshKeepW.fx fresh v)

theorem getpidImage : ImageCalls (· = 31) := by
  intro w e sig b j i n ip l v entry call nr ne lt cov user alive
  have num : regRax (traceWith e sig b j).cpu = 31 := BitVec.eq_of_toNat_eq nr
  obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
    fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
      (SlotModel.SysTransition.GetpidRow.Framed.getpidAnswer ent.origin num)
  exact framedImage ne entry call (by omega) plan lt user

theorem refusedImage {v : Fin 16} (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j)
    (ne : v ≠ i) (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ImageCut w e sig b v j l := by
  obtain ⟨_,_,_,pos,_,plan⟩ := SlotModel.SysTransition.History.VisitRefusal.refusalPlan call nr
  exact framedImage ne entry call pos plan lt user

theorem forkImage : ImageCalls (· = 22) := by
  intro w e sig b j i n ip l v entry call nr ne lt cov user alive
  obtain ⟨t,m,a,tm,ml,app,_,_,ans,peers,_⟩ :=
    ProcessFiles.forkReceipt entry call nr lt user
  have fr := peers v ne (alive j (Nat.le_refl _) (Nat.le_of_lt lt))
  exact ImageCut.ofAnswer (Nat.lt_trans app.order tm) ml ans
    (fr.1.mono fun _ hp => hp.survivor) fr.2.1 ne
    (fr.1.mono fun _ hp => .inl (.inr (.inl hp)))

end Kernel.Proofs.Direct.ProcessSwitch
