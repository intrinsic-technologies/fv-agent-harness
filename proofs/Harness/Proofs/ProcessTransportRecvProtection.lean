import Harness.Proofs.ProcessTransportRecvWrites
import Harness.Proofs.ProcessTransportRecvFrame
import Harness.Proofs.ServiceSecureBlock

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {entry s u : Slot.CPU}

structure Preserves (s u : Slot.CPU) (top : Nat) : Prop where
  change : Binary.Change s u Secure.dataStart top
  flags : Secure.SameFlags s u
  keep : ∀ a, Secure.Protected a → a.toNat + 360 < (stackPtr s).toNat →
    PhysicalMemory.read u.external a = PhysicalMemory.read s.external a

theorem Writes.preserves (h : CallbackOutput s s u) (args : bioArguments entry s)
    (ip : s.RIP = pcAt ServiceSite.receiveBlock) :
    Preserves s u (stackPtr entry).toNat := by
  obtain ⟨_,_,_,_,lo,hi,whereAt,_⟩ := args (.inr ip)
  change 0x103ef1000 + 376 ≤ (stackPtr s).toNat at lo
  change (stackPtr s).toNat + 8 ≤ (stackPtr entry).toNat at hi
  change (0x100060130 ≤ (gpr s 6).toNat ∧
    (gpr s 6).toNat + (gpr s 2).toNat ≤ 0x100160678) ∨
    ((stackPtr s).toNat + 8 ≤ (gpr s 6).toNat ∧
    (gpr s 6).toNat + (gpr s 2).toNat ≤ (stackPtr entry).toNat) at whereAt
  refine ⟨⟨h.rights,?_⟩,?_,?_⟩
  · intro x outside
    unfold Secure.dataStart at outside
    exact h.other _ (by unfold Modified; omega)
  · intro a flag
    have pos : a.toNat = 0x100060128 ∨ a.toNat = 0x100160678 ∨ a.toNat = 0x10006012c := by
      rcases flag with rfl | rfl | rfl <;> decide
    exact h.other a (by unfold Modified; omega)
  · intro a protectedByte under
    unfold Secure.Protected at protectedByte
    exact h.other _ (by unfold Modified; omega)

theorem Preserves.delta {top : Nat} (p : Preserves s u top)
    (free : 0x103ef1000 + 360 ≤ (stackPtr s).toNat) : Secure.Delta s u top := by
  refine ⟨p.change,?_⟩
  intro a guard
  exact p.keep a guard (by unfold Secure.Protected at guard; omega)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
