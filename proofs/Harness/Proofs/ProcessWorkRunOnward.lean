import Harness.Proofs.ProcessWorkRunWalk
import Harness.Proofs.ProcessWorkRunRelease

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1900000
namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.Harness Harness.Spec.Runtime Harness.Spec.Headline JobChannel.Gate
open Kernel.Spec.Guarantees
open ProcessView (Call Next nr)
open ToolsShared Harness.Proofs.ProcessDisclosure
open ProcessResults.Run (PumpSession PartialPump)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n i j h l pc : Nat} {f : Frame} {s t : CPU}
    {es : List ResultIO.Event} {a : Tools.Action}

def onward (r : KernelRun) (k h i : Nat) (f : Frame) : Live :=
  fun es j s => Here r k h i f es j s ∧ es ≠ []

def CommandRead (r : KernelRun) (h : Nat) : Prop :=
  ProcessView.Endpoint r.state 1 h (Pipes.index JobChannel.Harness.Pipe.command) false ∧
    (nr r.state h = 0 ∨ nr r.state h = 2)

def Later (r : KernelRun) (h : Nat) : Prop :=
  nr r.state h ∈ [4,27] ∨ CommandRead r h

theorem onwardRoute (w : Walk r k n h) (now : onward r k h i f es j s) (path : Guard s t) :
    ∃ l, j ≤ l ∧ onward r k h i f es l t := by
  obtain ⟨l,bound,after⟩ := now.1.route w path
  exact ⟨l,bound,after,now.2⟩

theorem onwardResume (w : Walk r k n h) (later : Later r h)
    (now : onward r k h i f es j s) (req : Request s pc)
    (disjoint : (gpr s 0).toNat ∉ [4,27])
    (safe : ∀ u, Here r k h i f es u s → ProcessTools.SafeRequest r u a) :
    ∃ e t, j ≤ e.issue ∧ onward r k h i f es e.issue s ∧ Resume r k n e s t pc ∧
      onward r k h i f (es ++ [e]) e.resume t := by
  obtain ⟨u,le,atU,issued⟩ := now.1.issue w req
  have before : u < h := by
    apply Nat.lt_of_le_of_ne atU.le
    intro eq
    subst u
    rcases later with alloc | ⟨endpt,read | read⟩
    · rw [nr,atU.active.toSample.rax] at alloc
      exact disjoint alloc
    · exact (safe _ atU).read read endpt
    · rw [nr,atU.active.toSample.rax] at read
      have allowed := req.number
      rw [read] at allowed
      exact (by decide : 2 ∉ ([0,1,4,5,8,10,11,15,22,24,27,30] : List Nat)) allowed
  obtain ⟨v,hi,next⟩ := w.next atU.active.user before
  obtain ⟨t,res,after⟩ := atU.resume w req issued next hi (safe _ atU).read
  exact ⟨⟨u,v⟩,t,le,⟨atU,now.2⟩,res,after,by simp⟩

theorem StartCall.after (call : StartCall r a s es t pc) (earlier : es ≠ []) :
    (gpr t 0).toNat ∉ [4,27] := by
  cases call with
  | pipe => exact (earlier rfl).elim
  | fork _ _ num _ => rw [num]; decide
  | shut num _ _ | close num _ _ _ _ => rw [num]; decide

theorem Walk.opening (w : Walk r k n h) (later : Later r h)
    (tool : a.tool = .run) : Opening r k n i f a s (onward r k h i f) False where
  past := fun now => now.1.past
  bound := fun now => Nat.le_trans now.1.le (Nat.le_of_lt w.high)
  route := fun now path => .inr (onwardRoute w now path)
  resume := by
    intro es b u q now req call
    have disjoint := call.after now.2
    obtain ⟨e,v,le,actual,res,after⟩ := onwardResume w later now req disjoint
      (fun _ here => call.safe tool here.active.toSample)
    refine .inr ⟨e,v,le,actual,res,after,?_⟩
    intro num _
    apply False.elim
    apply disjoint
    rw [← res.before.rax]
    change e.nr r ∈ [4,27]
    rw [num]
    decide

theorem Walk.pump (w : Walk r k n h) (later : Later r h)
    (start : FirstUser r.state k) (retained : Capture.PendingRetention r k n) :
    PumpSession r k n i f a (onward r k h i f) False where
  past := fun now => now.1.past
  bound := fun now => Nat.le_trans now.1.le (Nat.le_of_lt w.high)
  here := fun now => now.1.active.toSample
  maps := fun now => now.1.active.toSample.maps
  route := fun now path => .inr (onwardRoute w now path)
  resume := by
    intro events b u q now req call opened
    have disjoint : (gpr u 0).toNat ∉ [4,27] :=
      (by decide : ∀ v ∈ ([0,5,24,30] : List Nat), v ∉ [4,27]) _ call.number
    exact .inr (onwardResume (a := a) w later now req disjoint (fun _ here =>
      pumpSafe start retained here.past (Nat.le_trans here.le (Nat.le_of_lt w.high))
        here.active.toSample call opened))

theorem Walk.release (w : Walk r k n h) (later : nr r.state h ∈ [4,27])
    (user : FirstUser r.state k) (retained : Capture.PendingRetention r k n)
    (files : ProcessView.Files.History large r.state k (k+n)) (allocate : Capture.Allocate r k n)
    (drain : PartialPump r k n) (tool : a.tool = .run) (entry : Entry s f a)
    (here : Here r k h i f [] j t) (pipe : AtPipe s t) (issued : ProcessTools.Issued r 1 j t)
    (next : Next r.state 1 j l) (hi : l ≤ h) (ok : 0 ≤ (r.state l).cpu.GPR[0].toInt)
    (free : Capture.FreePair r j) : Released r l h := by
  have number : nr r.state j = 27 := by rw [nr,here.active.toSample.rax,pipe.number]; rfl
  obtain ⟨v,reply,after⟩ := here.resume w pipe.req issued next hi (by intro; omega)
  let first := ResultIO.Event.mk j l
  have call : Capture.PipeCall r first := ⟨number,(pipe.arguments reply).2.2,ok⟩
  obtain ⟨row,created⟩ := allocate first ⟨reply.lo,reply.call,reply.next,reply.hi⟩ call free
  obtain ⟨z,path,parent,mem,code,_⟩ := pipe.leave entry reply
  have ds := pipe.descriptors entry reply created parent mem
  obtain ⟨m,_,returned⟩ := after.route w path
  have live : onward r k h i f [first] m z := ⟨returned,by simp⟩
  obtain ⟨b,u,_,receipt⟩ := (afterPipe (w.opening (.inl later) tool) entry files live parent ds
    code call free created).resolve_left id
  exact (receipt.release (j := h) drain (w.pump (.inl later) user retained) entry tool
    (fun atVisit => atVisit.1.le)).resolve_left id

end Harness.Proofs.ProcessWorkRun
