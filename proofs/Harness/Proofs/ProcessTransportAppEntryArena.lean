import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Spec.Headline (mbedReturn serviceArrival serviceUser)
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (SetupOp slotCpu)
open scoped JobChannel.Startup.Virtual

def ArenaBefore (r : KernelRun) (k i : Nat) : Prop :=
  ∃ m b, k ≤ m ∧ m < b ∧ b < i ∧ serviceArrival r m 0x10f7b = true ∧
    (slotCpu r m).RIP = pcAt 0x13cf ∧ SetupOp.arena.input (slotCpu r (m+1)) ∧
    serviceUser r b = true ∧ (slotCpu r b).RIP = pcAt 0x13d4 ∧
    mbedReturn (slotCpu r (m+1)) (slotCpu r b)

def ArenaRequired (r : KernelRun) (k i : Nat) (f : SecureForeign) : Prop :=
  f ≠ .mbedtls_memory_buffer_alloc_init → f ≠ .mbedtls_ssl_init →
  f ≠ .mbedtls_ssl_config_init → f ≠ .mbedtls_x509_crt_init → ArenaBefore r k i

variable {r : KernelRun} {k i j : Nat} {f : SecureForeign}

theorem ArenaBefore.mono (h : ArenaBefore r k i) (le : i ≤ j) : ArenaBefore r k j := by
  obtain ⟨m,b,km,mb,bi,w⟩ := h
  exact ⟨m,b,km,mb,Nat.lt_of_lt_of_le bi le,w⟩

theorem ArenaBefore.required (h : ArenaBefore r k i) : ArenaRequired r k i f :=
  fun _ _ _ _ => h

end JobChannel.HTTPS.Agent.ServiceElf.Transport
