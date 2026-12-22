import Harness.Proofs.Guarantees.ReplyHistoryBoot
import Harness.Proofs.HighMainRejectWalkSpec
import Harness.Proofs.ProcessTransportCursorJournalCut

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Harness.Spec.Headline
open JobChannel.Startup (pcAt)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable (JournalQuiet)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Passage (r : KernelRun) (k n l m : Nat) (s : Slot.CPU) : Prop where
  le : l ≤ m
  bound : k+m ≤ k+n
  visit : Boundary r (k+m) s
  quiet : JournalQuiet r (k+l) (k+m)
  calls : PostCalls r (k+l) (k+m)

namespace Passage

variable {r : KernelRun} {k n l m : Nat} {s u : Slot.CPU}

theorem walk (p : Passage r k n l m s) (run : HighMain.Run r k (k+n))
    (follow : HighMain.JournalWalk) (path : CertWalk s u) (target : JournalTarget u.RIP) :
    JournalCut r (k+l) (k+n) ∨
    ∃ j, m ≤ j ∧ Passage r k n l j u ∧ (m = j → s = u) ∧
      (m < j → ∀ off, u.RIP = pcAt off → serviceArrival r (k+j-1) off = true) := by
  rcases follow run p.bound p.visit path target with ⟨quiet,calls⟩ |
    ⟨j,le,hi,visit,quiet,calls,eq,arrive⟩
  · exact .inl ⟨p.quiet.join quiet,p.calls.append calls⟩
  · exact .inr ⟨j,le,⟨Nat.le_trans p.le le,hi,visit,p.quiet.join quiet,p.calls.append calls⟩,eq,arrive⟩

theorem arrive (p : Passage r k n l m s) (run : HighMain.Run r k (k+n))
    (follow : HighMain.JournalWalk) (path : CertWalk s u) {off : Nat}
    (ip : u.RIP = pcAt off) (target : JournalTarget (pcAt off)) (moved : s.RIP ≠ pcAt off) :
    JournalCut r (k+l) (k+n) ∨
    ∃ j, m < j ∧ Passage r k n l j u ∧ serviceArrival r (k+j-1) off = true := by
  rcases p.walk run follow path (by rw [ip]; exact target) with cut | ⟨j,le,q,eq,hit⟩
  · exact .inl cut
  have lt : m < j := Nat.lt_of_le_of_ne le fun same =>
    moved ((congrArg (fun cpu : Slot.CPU => cpu.RIP) (eq same)).trans ip)
  exact .inr ⟨j,lt,q,hit lt off ip⟩

theorem step (p : Passage r k n l m s) (run : HighMain.Run r k (k+n))
    (follow : HighMain.JournalStep) (edge : CertStep s u) {off : Nat}
    (ip : u.RIP = pcAt off) (target : JournalTarget (pcAt off)) :
    JournalCut r (k+l) (k+n) ∨
    ∃ j, m < j ∧ Passage r k n l j u ∧ serviceArrival r (k+j-1) off = true ∧
      (r.state (k+j-1)).cpu.RIP = s.RIP := by
  rcases follow run p.bound p.visit edge (by rw [ip]; exact target) with ⟨quiet,calls⟩ |
    ⟨j,lt,hi,visit,quiet,calls,hit,source⟩
  · exact .inl ⟨p.quiet.join quiet,p.calls.append calls⟩
  · exact .inr ⟨j,lt,⟨Nat.le_trans p.le (Nat.le_of_lt lt),hi,visit,p.quiet.join quiet,
      p.calls.append calls⟩,hit off ip,source⟩

end Passage
end Harness.Proofs.ReplyHistory
