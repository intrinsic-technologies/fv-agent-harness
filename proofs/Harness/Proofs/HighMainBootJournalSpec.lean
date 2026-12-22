import Harness.Proofs.HighMainBootSpec
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open _root_.Harness.Proofs.Headline.Transport (Reach)
open _root_.Harness.Spec.Runtime (large)
open JobChannel.Startup (pcAt)
open Kernel.Spec.Guarantees.ProcessView (Call nr)
open Slot.ProcessLaunch (ServiceGuest)
open AppWalk (Resting)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

/-- Only the startup journal includes the token syscall. The request and
TLS journals keep their existing set of permitted calls. -/
def StartupCalls (r : KernelRun) (start stop : Nat) : Prop :=
  ∀ j, start ≤ j → j < stop → Call large r.state 0 j →
    nr r.state j ∈ [32,33,34,35] ∨
      (nr r.state j = 36 ∧ (r.state j).cpu.RIP = pcAt 0x198d)

namespace StartupCalls
variable {r : KernelRun} {i j l : Nat}

theorem ofPost (calls : PostCalls r i j) : StartupCalls r i j :=
  fun _ lo hi call => .inl (calls _ lo hi call)

theorem append (h : StartupCalls r i j) (more : PostCalls r j l) : StartupCalls r i l := by
  intro m lo hi call
  rcases Nat.lt_or_ge m j with early | late
  · exact h m lo early call
  · exact .inl (more m late hi call)

theorem noRead (h : StartupCalls r i l) :
    ∀ j, i ≤ j → j < l → Call large r.state 0 j → nr r.state j ≠ 0 ∧ nr r.state j ≠ 2 := by
  intro j lo hi call
  rcases h j lo hi call with ok | ⟨eq,_⟩
  · constructor <;> intro bad <;> rw [bad] at ok <;> revert ok <;> decide
  · rw [eq]; decide

theorem noWrite (h : StartupCalls r i l) :
    ∀ j, i ≤ j → j < l → Call large r.state 0 j → nr r.state j ≠ 1 ∧ nr r.state j ≠ 3 := by
  intro j lo hi call
  rcases h j lo hi call with ok | ⟨eq,_⟩
  · constructor <;> intro bad <;> rw [bad] at ok <;> revert ok <;> decide
  · rw [eq]; decide

end StartupCalls

structure StartupLinked (start : Nat) (r : KernelRun) (k n t : Nat) (s : Slot.CPU) : Prop
    extends Boundary r (k+n) s where
  reach : Reach (AppWalk.config r k) {}
  bound : k+n ≤ t
  quiet : JournalQuiet r start (k+n)
  calls : StartupCalls r start (k+n)

abbrev StartupCut (r : KernelRun) (start stop : Nat) : Prop :=
  JournalQuiet r start stop ∧ StartupCalls r start stop

def BootJournal : Prop :=
  ∀ {r : KernelRun} {start k n t : Nat} {s root : Slot.CPU},
    Run r k t → ServiceGuest r k s → ColdMain r k s root →
    JournalLinked start r k n t (AppWalk.config r k) {} root →
    StartupCut r start t ∨
      ∃ m u, n < m ∧ StartupLinked start r k m t u ∧
        Resting r k {} u ∧ Code.Supplies root ∧ Decode.Loaded root.external ∧
        ∃ began, Code.Header root u (Main.bootKey r k) (Main.start began) ∧
          Code.Prefix .requestHead u []

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
