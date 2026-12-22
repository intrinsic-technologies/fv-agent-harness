import Kernel.Proofs.AssemblySliceVisit
import Kernel.Proofs.RunGuardOrigin
import Kernel.Proofs.UserRunDirect
import Kernel.Proofs.SysTransitionPidDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y a : PlatformState} {k i n : Nat} {Z : Resume.Post} {P : Check}

namespace Slice
open X86 X86Proofs Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall PidVisit PidPending)
open SlotModel.Schedule (owner current Visit VisitStep successor change_to_user)
open Direct.Schedule (procTF)

variable {j l t m n : Nat} {c d z : PlatformState} {ip entry sp : Addr} {o : StepObs}

open SlotModel.Schedule (modeAddr Parked LoggedVisit switch_visit)
open Direct.Schedule (Logged)
open RunGuardCold (FirstStop)
variable {up : Bool} {srcIP srcSP : Addr} {S : Invariant} {cost : Nat}
open RunGuardCold (EnteredCall Route RequestBytes FirstDevice)
open SlotModel.SysTransition.History (Scheduled deliveries getpidPhysical)
open SlotModel.SysTransition (AtDispatchEntry pidValue)
variable {later : Invariant}

abbrev DirectDispatch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (ip : Addr) :=
  AtDispatchEntry w e sig b j 0 ip (j+1) (traceWith e sig b (j+1))

def PickTime (s : TraceStates) (j k : Nat) : Prop :=
  k = j+1 + 202 + 2 * (deliveries s k - deliveries s (j+1))

theorem pickDirect (call : IssuedCall w e sig b j 0 3 ip)
    (direct : DirectDispatch w e sig b j ip)
    (nr : regRax (traceWith e sig b j).cpu = 31)
    (peer : Peer (traceWith e sig b j) entry sp)
    (run : ProcessRun.field (traceWith e sig b j) 1 ProcessRun.lm.procStateOff = 1) :
    Resume.PlanCost e sig (Tick w e sig b) 202 (j+1) (traceWith e sig b (j+1))
      (fun k d => Ready w e sig b j 3 ip entry sp k d ∧ PickTime (traceWith e sig b) j k) := by
  apply (getpidPhysical direct call.env nr).weaken
  rintro k d ⟨out,time⟩
  have p : PidVisit w e sig b j 3 0 ip k d :=
    ⟨call,nr,j+1,_,.zero _ _,out⟩
  have q := p.queued
  obtain ⟨_,next,result⟩ := q.firstTasks p.firstPid run
  have ctx := q.context (by decide : (1 : Fin 16) ≠ 0) peer.context
  exact ⟨⟨p,⟨q.owner.trans peer.owned,ctx,peer.ipLow,peer.spLow⟩,q.currentWord,next,
    result,peer.context⟩,time⟩

theorem Ready.switch (q : Ready w e sig b j 3 ip entry sp k x)
    (hb : Booted pin w e b)
    (caller : User w e sig b j (traceWith e sig b j) 0)
    (old : DmaRun.Dual up e sig b (j+1) (traceWith e sig b (j+1)))
    (mode : memLoad (traceWith e sig b j).cpu.external (modeAddr 0) 32 = 0) :
    Resume.PlanCost e sig (Tick w e sig b) 240 k x (Landing w e sig b up j ip entry sp k x) := by
  have p := q.pid.queued
  obtain ⟨common,dev⟩ := q.pid.dualCommons hb caller old
  have parked := Parked.of_answer q.pid.issued.start.origin p.answer ((p.mode 0).trans mode)
  have sched := switch_visit (k := k) (sig := sig) (ip := entry) (sp := sp) hb.2.1 p.selected
    p.answer.toAtSchedule q.current q.peer.owned q.runnable q.peer.context q.peer.ipLow q.peer.spLow
  apply (sched.history.map (Q := Tick w e sig b) (fun _ _ _ _ _ c => VisitStep.loggedTick c b)).weaken
  rintro l y ⟨logs,_,v⟩
  have visit := v.visit
  obtain ⟨later,held,_⟩ := dev.visit (i := 0) hb q.pid.index.2.1 q.peer.context parked visit
  obtain ⟨cpu,tables⟩ := visit.userCut hb common.tables q.pid.conditions.mxcsr logs
  have user := FsRun.visit_user q.pid caller q.runnable logs visit cpu tables later.assembly
  rw [q.pid.firstPid] at held
  exact ⟨q.finish visit,logs,v,common,dev,later,dev.visit_acq hb (Logged.span logs),held,user⟩

def ReturnedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (up : Bool) (j : Nat) (ip entry sp : Addr) : Resume.Post :=
  fun l y => ∃ k x, j+203 ≤ k ∧ k+240 ≤ l ∧ PickTime (traceWith e sig b) j k ∧
    Span e sig (Tick w e sig b) (j+1) (traceWith e sig b (j+1)) k x ∧
    Span e sig (Tick w e sig b) k x l y ∧ Landing w e sig b up j ip entry sp k x l y

theorem ReturnedAt.arrived (h : ReturnedAt w e sig b up j ip entry sp l y) :
    Arrived w e sig b up j ip entry sp 202 l y := by
  obtain ⟨k,x,lo,hi,_,path,tail,v⟩ := h
  exact ⟨k,x,lo,hi,path,tail,v⟩

theorem returnPlan (hb : Booted pin w e b) (call : IssuedCall w e sig b j 0 3 ip)
    (direct : DirectDispatch w e sig b j ip)
    (nr : regRax (traceWith e sig b j).cpu = 31)
    (caller : User w e sig b j (traceWith e sig b j) 0)
    (dev : DmaRun.Dual up e sig b (j+1) (traceWith e sig b (j+1)))
    (peer : Peer (traceWith e sig b j) entry sp)
    (mode : memLoad (traceWith e sig b j).cpu.external (modeAddr 0) 32 = 0)
    (run : ProcessRun.field (traceWith e sig b j) 1 ProcessRun.lm.procStateOff = 1) :
    Resume.PlanCost e sig (Tick w e sig b) 442 (j+1) (traceWith e sig b (j+1))
      (ReturnedAt w e sig b up j ip entry sp) := by
  refine (pickDirect call direct nr peer run).history.bind (m := 240) ?_
  rintro k x ⟨early,lo,q,time⟩
  apply (q.switch hb caller dev mode).history.weaken
  rintro l y ⟨last,hi,v⟩
  exact ⟨k,x,lo,hi,time,early,last,v⟩

theorem chosenCall (hb : Booted pin w e b) (h : EnteredCall w e sig b j ip) :
    ∃ up entry sp, DirectDispatch w e sig b j ip ∧
      Resume.PlanCost e sig (Tick w e sig b) 442 (j+1) (traceWith e sig b (j+1))
        (ReturnedAt w e sig b up j ip entry sp) := by
  obtain ⟨slot,_,run⟩ := h.origin.slots
  obtain ⟨entry,sp,ctx,low,stack⟩ := slot.peer
  obtain ⟨up,dev⟩ := h.device
  have direct := UserRun.directCall h.issued h.origin.single h.origin.tf
  exact ⟨up,entry,sp,direct,returnPlan (up := up) hb h.issued direct h.number h.origin.user
    dev ⟨slot.owned,ctx,low,stack⟩ slot.restored run⟩

def NextUser (later : Invariant) : Prop :=
  ∀ {w e sig b j ip up entry sp l y}, EnteredCall w e sig b j ip →
    ReturnedAt w e sig b up j ip entry sp l y → later w e sig b l y

theorem callMove (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (h : EnteredCall w e sig b j ip) (next : NextUser later) :
    Move (Route later) w e sig b (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨_,_,_,_,plan⟩ := chosenCall p.boot h
  apply Move.plan p plan (by decide) (fun _ _ _ _ _ t => t)
  intro l y _ _ landed
  exact ⟨landed.arrived.finish.1,landed.arrived.finish.2,.next (next h landed)⟩

def Following (later : Invariant) : Invariant := fun w e sig b l y =>
  (∃ j ip up entry sp, EnteredCall w e sig b j ip ∧
    ReturnedAt w e sig b up j ip entry sp l y) ∨ later w e sig b l y

theorem following : NextUser (Following later) := by
  intro w e sig b j ip up entry sp l y h done
  exact .inl ⟨j,ip,up,entry,sp,h,done⟩

theorem driver
    (boot : ∀ {w e b}, Booted pin w e b → ∀ sig, Startup FirstStop w e sig b)
    (other : ∀ {w e sig b k x}, Here w e sig b k x →
      Chosen FirstStop w e sig b k x → ¬ RequestBytes x →
      Move (Route (Following later)) w e sig b k x)
    (rest : ∀ {w e sig b k x}, Here w e sig b k x → Following later w e sig b k x →
      Stop w e sig b k x → Move (Route (Following later)) w e sig b k x) :
    Driver (Route (Following later)) :=
  Route.driver boot other (fun p h => callMove p h following) rest

end Slice
end Kernel.Proofs.Direct.Assembly
