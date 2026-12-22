import Harness.Proofs.Transport.ReceiveRoutineEdges
import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.LibTablesGeneric
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline (mbedCode mbedPc)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {root s u t : Slot.CPU}

theorem protectedAddress (h : u.RIP.toNat < 0x1000018cc ∨ 0x100004c6e ≤ u.RIP.toNat) :
    ProtectedTarget u := by
  have outside : ∀ p : BitVec 64, 0x1000018cc ≤ p.toNat → p.toNat < 0x100004c6e →
      u.RIP ≠ p := by
    intro p lo hi eq
    rw [eq] at h
    omega
  exact ⟨outside (pcAt 0x49b8) (by decide) (by decide),
    outside (pcAt 0x1a82) (by decide) (by decide),
    fun eq => (outside (pcAt 0x18cc) (by decide) (by decide) eq).elim⟩

theorem protectedReturn (code : mbedCode u.RIP) : ProtectedTarget u := by
  simp only [mbedCode,mbedPc,Bool.and_eq_true,decide_eq_true_eq] at code
  change 0x100004c6e ≤ u.RIP.toNat ∧ u.RIP.toNat < 0x100026d6b at code
  exact protectedAddress (.inr code.1)

theorem Edges.initialTarget (h : Edges root s t) (last : ProtectedTarget t) :
    ProtectedTarget s := by
  cases h with
  | nil => exact last
  | cons body _ _ _ => exact protectedAddress (.inl (Nat.lt_trans body.2 (by decide)))

theorem Edges.toProtected (h : Edges root s t)
    (room : Launch.Machine.srcEnd + 360 ≤ (stackPtr root).toNat) :
    ProtectedTarget t → ProtectedWalk s t := by
  have high : Launch.Machine.srcEnd ≤ (stackPtr root).toNat - 32 := by omega
  have safe : Launch.Machine.dstEnd ≤ (stackPtr root).toNat - 32 :=
    Nat.le_trans (by decide) high
  induction h with
  | nil => exact fun _ => .nil _
  | cons _ step writes tail ih =>
    intro last
    exact .cons step ⟨Code.preserve writes (.inr safe) (.inr high),
      LibFoot.GuestStore.above writes (Nat.le_trans (by decide) high)⟩
      (tail.initialTarget last) (ih last)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
