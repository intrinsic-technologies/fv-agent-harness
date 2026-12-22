import Harness.Proofs.ProcessTransportQueueProofUnsent
import Harness.Proofs.ProcessTransportCursorSession

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof

open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open Kernel.Spec.Machine (stackTop gpr)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure LiveTimeout (r : KernelRun) (k a b : Nat) : Prop where
  hit : callbackEntry r (k+a) = true
  nonempty : callbackData r (k+a) ≠ []
  later : a+1 < b
  user : serviceUser r (k+b) = true
  back : mbedReturn (slotCpu r (k+a+1)) (slotCpu r (k+b))
  status : gpr (slotCpu r (k+b)) 0 = 0xffff9800
  first : ∀ j, k+a+1 ≤ j → j < k+b → serviceUser r j = true →
    ¬ mbedCode (r.state j).cpu.RIP
  caller : ∃ i f, InLibrary r k i (k+a) f ∧ InLibrary r k i (k+b) f ∧
    ¬ CallbackSite (stackTop (slotCpu r (i+1)))

def Clear (z : Socket) (s : Slot.CPU) : Prop := Dead s ∨ z.q.pending = []

def Eligible (r : KernelRun) (k n : Nat) (z : Socket) (s : Slot.CPU) : Prop :=
  Dead s ∨ z.q.pending = [] ∨
    ∃ a b, LiveTimeout r k a b ∧ b ≤ n ∧
      (tlsTransportOut r k b).length = z.prior.length + 1 ∧
      z.q.pending = callbackData r (k+a) ∧ Unsent r (k+b) (k+n)

variable {r : KernelRun} {k n m : Nat} {z y : Socket} {s v : Slot.CPU}

theorem Clear.eligible (h : Clear z s) : Eligible r k n z s :=
  h.imp_right Or.inl

theorem Clear.keep (h : Clear z s) (dead : Dead s → Dead v)
    (same : y.q.pending = z.q.pending) : Clear y v :=
  h.imp dead (same.trans ·)

theorem Clear.preserve (h : Clear z s) (same : SameTransport s v) : Clear z v :=
  h.keep (fun d => d.preserve same) rfl

theorem Eligible.keep (h : Eligible r k n z s) (le : n ≤ m)
    (dead : Dead s → Dead v) (same : y.q.pending = z.q.pending)
    (prior : y.prior = z.prior) (silent : Unsent r (k+n) (k+m)) : Eligible r k m y v := by
  rcases h with d | empty | ⟨a,b,late,lo,idx,bytes,quiet⟩
  · exact .inl (dead d)
  · exact .inr (.inl (same.trans empty))
  · exact .inr (.inr ⟨a,b,late,Nat.le_trans lo le,by rw [prior,idx],same.trans bytes,
      quiet.join silent⟩)

theorem Eligible.preserve (h : Eligible r k n z s) (le : n ≤ m)
    (same : SameTransport s v) (silent : Unsent r (k+n) (k+m)) : Eligible r k m z v :=
  h.keep le (fun d => d.preserve same) rfl rfl silent

end JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof
