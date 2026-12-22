import Harness.Proofs.ProcessWorkRunStart
import Harness.Proofs.ProcessResultPumpPartial
import Harness.Proofs.ProcessDisclosureVisits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.HTTPS.Agent.ProcessResults.Run (PumpSession PartialPump)
open JobChannel.Harness Harness.Spec.Runtime Harness.Spec.Headline
open ToolsShared Harness.Proofs.ProcessDisclosure
open Kernel.Spec.Guarantees.ProcessView (Call nr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {s t : CPU} {a : Tools.Action} {f : Frame} {r : KernelRun}
  {k n i j l : Nat} {first fork shut close : ResultIO.Event} {row : ResultIO.Row} {live : Live}
  {es : List ResultIO.Event} {stop : Prop}

def Released (r : KernelRun) (l j : Nat) : Prop :=
  ∀ d ∈ [2,3], ∃ m, l ≤ m ∧ m < j ∧ Call large r.state 1 m ∧ nr r.state m = 5 ∧
    (r.state m).cpu.GPR[7].toNat = d

theorem released (win : Capture.Window r k n row first fork shut es close)
    (before : close.resume ≤ j) : Released r first.resume j := by
  have writer := win.visits.visit (e := shut) (by simp)
  have reader := win.visits.visit (e := close) (by simp)
  obtain ⟨firstBound,mid,finish,_⟩ := win.order
  have fv := win.visits.visit (e := fork) (by simp)
  have forkLt := fv.2.2.1.order
  have shutLt := writer.2.2.1.order
  have closeLt := reader.2.2.1.order
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨close.issue,by omega,by omega,reader.2.1,win.closeNr,win.closeFd⟩
  · exact ⟨shut.issue,by omega,by omega,writer.2.1,win.shutNr,win.shutFd⟩

theorem AfterPipe.release (h : AfterPipe r k n a s live first l t)
    (drain : PartialPump r k n) (session : PumpSession r k n i f a live stop)
    (entry : Entry s f a) (tool : a.tool = .run)
    (limit : ∀ {events m u}, live events m u → m ≤ j) :
    stop ∨ Released r first.resume j := by
  cases h with
  | @failed row fork shut close now _ win _ _ =>
    have calls := (session.past now).calls
    have endTime := (calls.2.1 close (by simp)).2.2
    exact .inr (released win (Nat.le_trans endTime (limit now)))
  | pumping now parent opened pid fd =>
    rcases drain session tool entry now parent opened pid fd with
      cut | ⟨reads,last,_,_,_,_,done,_,win,_⟩
    · exact .inl cut
    exact .inr (released win (limit done))

end Harness.Proofs.ProcessWorkRun
