import Harness.Proofs.ProcessWorkspaceGuardPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace Harness.Proofs.ProcessWorkspace.Guard
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.Harness
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Next Call)
open JobChannel.Startup
open ProcessTools (Active OffGate RunCondition SafeRequest Issued)
open ProcessResults (Request Resume)

variable {r : KernelRun} {k n i j u h l pc : Nat} {f : Frame} {a : Tools.Action}
  {origin s t : CPU} {P : RunCondition} {es : List ResultIO.Event}

private theorem offGate (req : Request s pc) : OffGate s := by
  have sites : ∀ p ∈ ([0x1072,0x10a4,0x1929,0x1954,0x1a42,0x1a8a,0x1b17,
      0x1c56,0x1c6d,0x1cb1,0x1cc7,0x1d0e,0x1d2d,0x1d9a,0x1dc8,0x1e07,0x1ee8,
      0x1ff2,0x20f0,0x225d] : List Nat),
      pcAt p ≠ ToolIO.toolArgsReturnPC ∧ pcAt p ≠ ToolIO.dispatchPC := by decide +kernel
  unfold OffGate
  rw [req.ip]
  exact sites pc req.instruction

theorem Here.record (v : Here r k n i f a origin P j u es h s)
    (req : Request s pc) (issue : Issued r 1 h s)
    (safe : SafeRequest r h a) (facts : a.tool = .run → P r k n i f a origin es h s) :
    Record r k n i f a origin P h :=
  ⟨es,s,pc,v.active,v.past,v.accepted,req,issue,safe,facts⟩

theorem Here.returned (v : Here r k n i f a origin P j u es h s)
    (w : Walk r k n u) (req : Request s pc) (issue : Issued r 1 h s)
    (safe : SafeRequest r h a) (facts : a.tool = .run → P r k n i f a origin es h s)
    (hi : l ≤ u) (edge : Next r.state 1 h l) (now : Active r l 1 t) :
    Here r k n i f a origin P j u (es ++ [⟨h,l⟩]) l t := by
  obtain ⟨_,hist,_⟩ := w.view.pipes
  have le := Nat.le_of_lt edge.order
  have same := ProcessTools.taken_same (ProcessTools.command_issues w.kernel w.cov hist)
    edge.start edge.away le (Nat.le_trans hi w.high) (by
      rintro _ endpoint (read | vector)
      · exact safe.read read endpoint
      · have number := req.number
        unfold ProcessView.nr at vector
        rw [v.active.toSample.rax] at vector
        rw [vector] at number
        exact (by decide : 2 ∉ ([0,1,4,5,8,10,11,15,22,24,27,30] : List Nat)) number)
  exact ⟨Nat.le_trans v.start le,hi,now,v.past.call edge same issue.call,
    ProcessTools.accepted_later v.accepted le same,
    History.extend v.history edge.away (fun _ _ => v.record req issue safe facts)⟩

theorem Here.resume (v : Here r k n i f a origin P j u es h s)
    (w : Walk r k n u) (more : ¬ Inside r k n i f a origin P j u)
    (req : Request s pc)
    (check : ∀ b, h ≤ b → b < k+n → Here r k n i f a origin P j u es b s →
      Call large r.state 1 b → SafeRequest r b a ∧ (a.tool = .run → P r k n i f a origin es b s)) :
    ∃ e : ResultIO.Event, ∃ t : CPU, h ≤ e.issue ∧ Here r k n i f a origin P j u es e.issue s ∧
      Resume r k n e s t pc ∧ Here r k n i f a origin P j u (es ++ [e]) e.resume t := by
  suffices all : ∀ d b, h ≤ b → u-b = d → Here r k n i f a origin P j u es b s →
      ∃ e : ResultIO.Event, ∃ t : CPU, h ≤ e.issue ∧ Here r k n i f a origin P j u es e.issue s ∧
        Resume r k n e s t pc ∧ Here r k n i f a origin P j u (es ++ [e]) e.resume t from
    all _ _ (Nat.le_refl _) rfl v
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro b lo left atB
    rcases Nat.eq_or_lt_of_le (Nat.le_trans atB.bound w.high) with last | lt
    · have before := atB.before more (offGate req) (fun cut _ => by omega)
      have hi := w.high
      omega
    rcases Visits.issue w.kernel w.cov w.view atB.past.lo lt atB.active req with
      ⟨miss,retry⟩ | issue
    · have before := atB.before more (offGate req) (fun _ call => (miss call).elim)
      obtain ⟨c,hi,edge⟩ := w.next atB.active.user before
      have later := edge.order
      have same := retry c (Nat.le_trans hi w.high) edge
      exact ih (u-c) (by omega) c (by omega) rfl (atB.quiet w miss hi edge same)
    obtain ⟨safe,facts⟩ := check b lo lt atB issue.call
    have before := atB.before more (offGate req) (fun _ _ => atB.record req issue safe facts)
    obtain ⟨c,hi,edge⟩ := w.next atB.active.user before
    obtain ⟨res,active⟩ := Visits.returned w.kernel w.cov w.view atB.past.lo
      (Nat.le_trans hi w.high) atB.active.toSample req issue edge
    exact ⟨⟨b,c⟩,ProcessTools.guest r c,lo,atB,res,atB.returned w req issue safe facts hi edge active⟩

end Harness.Proofs.ProcessWorkspace.Guard
