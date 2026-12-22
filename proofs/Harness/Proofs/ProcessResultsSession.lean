import Harness.Proofs.ProcessResultsTarget
import Harness.Proofs.ProcessToolsIssue
import Harness.Proofs.ProcessWorkVisitsResumeSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Next Call PipeHistory Attribution)
open ProcessTools (Active)
open Harness.Proofs.ProcessWorkspace (RequestReturns)

variable {r : KernelRun} {k n j l target i pc : Nat} {who : Attribution}
  {s t u : CPU} {f : Frame} {a : Tools.Action} {bytes : Bytes} {es : List ResultIO.Event}

structure Visits (r : KernelRun) (k n target : Nat) (who : Attribution) : Prop where
  kernel : Kernel
  cov : r.Covered (k+n)
  goal : Target r k n target
  history : PipeHistory who large r.state k (k+n)
  pv : ToolsView r k n
  motion : ProcessTools.Follows r k n 1
  returns : RequestReturns r k n
  scratch : Harness.Proofs.ProcessWorkspace.ScratchIsolated r k n

structure Before (r : KernelRun) (k target i : Nat) (f : Frame) (bytes : Bytes)
    (es : List ResultIO.Event) (j : Nat) (s : CPU) : Prop where
  le : j ≤ target
  past : Past r k j i f es
  active : Active r j 1 s
  sent : Pipes.sent r k (j-k) .result = bytes

theorem Before.high (h : Before r k target i f bytes es j s) (v : Visits r k n target who) :
    j < k+n := Nat.lt_of_le_of_lt h.le v.goal.hi

theorem Before.retry (h : Before r k target i f bytes es j s)
    (v : Visits r k n target who) (no : ¬ Call large r.state 1 j)
    (bound : l ≤ target) (next : Next r.state 1 j l) (now : Active r l 1 t) :
    Before r k target i f bytes es l t := by
  obtain ⟨same,rest⟩ := (Quiet.noCall no).streams v.kernel v.cov v.history next
    (Nat.le_trans bound (Nat.le_of_lt v.goal.hi))
  exact ⟨bound,h.past.quiet next same no,now,rest.trans h.sent⟩

theorem Before.step (v : Visits r k n target who) (op : ToolsTrace.Step s t)
    (h : Before r k target i f bytes es j s) :
    ∃ l, j ≤ l ∧ Before r k target i f bytes es l t := by
  suffices all : ∀ fuel, ∀ j, Before r k target i f bytes es j s → target < j + fuel →
      ∃ l, j ≤ l ∧ Before r k target i f bytes es l t from
    all (target+1) j h (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro j state bound
    have := state.le
    omega
  | succ fuel ih =>
    intro j state bound
    obtain ⟨no,move⟩ := v.motion j state.past.lo (state.high v) s t state.active op
    obtain ⟨m,le,next⟩ := v.goal.next v.kernel v.cov state.active.user
      ((Quiet.noCall no).strict v.goal state.le)
    have lt := next.order
    rcases move m (Nat.le_trans le (Nat.le_of_lt v.goal.hi)) next with retry | advanced
    · obtain ⟨l,ml,out⟩ := ih m (state.retry v no le next retry) (by omega)
      exact ⟨l,by omega,out⟩
    · exact ⟨m,Nat.le_of_lt lt,state.retry v no le next advanced⟩

theorem Before.route (h : Before r k target i f bytes es j s)
    (v : Visits r k n target who) (path : Route s t) :
    ∃ l, j ≤ l ∧ Before r k target i f bytes es l t := by
  induction path generalizing j with
  | nil => exact ⟨j,Nat.le_refl _,h⟩
  | cons op _ ih =>
    obtain ⟨m,le,more⟩ := Before.step v op h
    obtain ⟨l,le',last⟩ := ih more
    exact ⟨l,Nat.le_trans le le',last⟩

private theorem requestSite (req : Request s pc) : pc ∈ ProcessTools.syscallSites := by
  have inside : ([0x1072,0x10a4,0x1929,0x1954,0x1a42,0x1a8a,0x1b17,
      0x1c56,0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1d9a,0x1dc8,0x1e07,0x1ee8,
      0x1ff2,0x20f0,0x225d] : List Nat).all
        (fun i => decide (i ∈ ProcessTools.syscallSites)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp inside pc req.instruction)

theorem Before.trap (h : Before r k target i f bytes es j s)
    (v : Visits r k n target who) (site : pc ∈ ProcessTools.syscallSites)
    (image : Loaded s.external) (ip : s.RIP = pcAt pc) :
    ∃ m, j ≤ m ∧ Before r k target i f bytes es m s ∧ Call large r.state 1 m := by
  suffices all : ∀ fuel, ∀ j, Before r k target i f bytes es j s → target < j + fuel →
      ∃ m, j ≤ m ∧ Before r k target i f bytes es m s ∧ Call large r.state 1 m from
    all (target+1) j h (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro j state bound
    have := state.le
    omega
  | succ fuel ih =>
    intro j state bound
    rcases state.active.issue v.kernel v.cov v.pv state.past.lo (state.high v)
        image site ip with ⟨no,again⟩ | issued
    · obtain ⟨l,le,next⟩ := v.goal.next v.kernel v.cov state.active.user
        ((Quiet.noCall no).strict v.goal state.le)
      have lt := next.order
      have retry := again l (Nat.le_trans le (Nat.le_of_lt v.goal.hi)) next
      obtain ⟨m,later,now,call⟩ := ih l (state.retry v no le next retry) (by omega)
      exact ⟨m,by omega,now,call⟩
    · exact ⟨j,Nat.le_refl _,state,issued.call⟩

def running (r : KernelRun) (k target i : Nat) (f : Frame) (a : Tools.Action)
    (bytes : Bytes) : Live := fun es j s =>
  Before r k target i f bytes es j s ∧ ToolIO.Accepted r k j i f a

private theorem stillAccepted {es' : List ResultIO.Event}
    (accepted : ToolIO.Accepted r k j i f a) (le : j ≤ l)
    (h : Before r k target i f bytes es' l t) : ToolIO.Accepted r k l i f a :=
  ProcessTools.accepted_later accepted le (same_command accepted.1 h.past.current le).symm

theorem Visits.session (v : Visits r k n target who) (i : Nat) (f : Frame) (a : Tools.Action)
    (bytes : Bytes) : Session r k n i f a (running r k target i f a bytes) := by
  refine ⟨fun h => h.1.past,fun h => h.2,fun h => Nat.le_of_lt (h.1.high v),
    fun h => h.1.active.toSample,fun h => h.1.active.maps,?_,?_⟩
  · intro es j s t h path
    obtain ⟨l,le,now⟩ := h.1.route v path
    exact ⟨l,le,now,stillAccepted h.2 le now⟩
  · intro es j s pc h req
    obtain ⟨m,le,state,call⟩ := h.1.trap v (requestSite req) req.image req.ip
    have accepted := stillAccepted h.2 le state
    have quiet := req.quiet v.scratch state.active.toSample state.past.lo (state.high v)
    obtain ⟨l,bound,next⟩ := v.goal.next v.kernel v.cov state.active.user
      (quiet.strict v.goal state.le)
    have hi := Nat.le_trans bound (Nat.le_of_lt v.goal.hi)
    obtain ⟨same,sent⟩ := quiet.streams v.kernel v.cov v.history next hi
    obtain ⟨t,ret,active⟩ := v.returns state.past.lo hi state.active req call next
    exact ⟨⟨m,l⟩,t,le,⟨state,accepted⟩,ret,
      ⟨bound,state.past.call next same call,active,sent.trans state.sent⟩,
      ProcessTools.accepted_later accepted (Nat.le_of_lt next.order) same⟩

end JobChannel.HTTPS.Agent.ProcessResults
