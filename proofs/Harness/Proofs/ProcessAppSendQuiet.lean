import Harness.Proofs.ProcessAppSendPath
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open JobChannel.Startup (pcAt)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem QuietSite.target {pc : BitVec 64} (h : QuietSite pc) : JournalTarget pc :=
  ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

def JournalStep : Prop :=
  ∀ {r : KernelRun} {start k n t : Nat} {cfg : FilterConfig} {z : Socket} {s u : Slot.CPU},
    JournalLinked start r k n t cfg z s → Horizon r k t → ViewAt r k t → ExecutesForms r t →
    ServiceStep s u → QuietSite u.RIP →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨
      ∃ m, n < m ∧ JournalLinked start r k m t cfg z u ∧
        (∀ i, u.RIP = pcAt i → serviceArrival r (k+m-1) i = true) ∧
        (r.state (k+m-1)).cpu.RIP = s.RIP

def JournalWalk : Prop :=
  ∀ {r : KernelRun} {start k n t : Nat} {cfg : FilterConfig} {z : Socket} {s u : Slot.CPU},
    JournalLinked start r k n t cfg z s → Horizon r k t → ViewAt r k t → ExecutesForms r t →
    CleanWalk s u →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨
      ∃ m, n ≤ m ∧ JournalLinked start r k m t cfg z u ∧ (n = m → s = u)

theorem journalWalkOfStep (step : JournalStep) : JournalWalk := by
  intro r start k n t cfg z s u h p view forms walk
  induction walk generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,h,fun _ => rfl⟩
  | cons edge site _ ih =>
    rcases step h p view forms edge site with done | ⟨l,lt,next,_⟩
    · exact .inl done
    rcases ih next with done | ⟨m,le,last,_⟩
    · exact .inl done
    exact .inr ⟨m,by omega,last,fun eq => False.elim (by omega)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
