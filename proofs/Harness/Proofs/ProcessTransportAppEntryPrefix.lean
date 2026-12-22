import Harness.Proofs.ProcessTransportActiveSetup

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open _root_.Harness.Spec.Headline (mbedCode mbedReturn serviceUser)
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (TlsPending)
open Kernel.Spec.Machine (stackTop)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def configurationCalls : List SecureForeign :=
  [.psa_crypto_init,.mbedtls_ssl_config_defaults,.mbedtls_x509_crt_parse_der_nocopy,
   .mbedtls_ssl_conf_authmode,.mbedtls_ssl_conf_ca_chain,.mbedtls_ssl_conf_rng,
   .mbedtls_ssl_conf_alpn_protocols]

inductive ConfigPath (r : KernelRun) (k n : Nat) : Nat → Prop where
  | nil : ConfigPath r k n n
  | low {i m : Nat} (prior : ConfigPath r k n i) (le : i ≤ m)
      (user : serviceUser r m = true) (clean : CleanLow r i m) : ConfigPath r k n m
  | call {i m : Nat} {f : SecureForeign} (prior : ConfigPath r k n i)
      (later : i+1 < m) (member : f ∈ configurationCalls)
      (entry : InLibrary r k i (i+1) f)
      (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
      (pending : TlsPending r i (m-1))
      (back : mbedReturn (slotCpu r (i+1)) (slotCpu r m))
      (user : serviceUser r m = true)
      (region : ∀ x, i < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)
      (src : (slotCpu r i).RIP ≠ pcAt 0x90) : ConfigPath r k n m

def SetupPrefix (r : KernelRun) (k a : Nat) : Prop :=
  ∃ n, k ≤ n ∧ n ≤ a ∧ serviceUser r n = true ∧
    (slotCpu r n).RIP = pcAt 0x13f8 ∧ ConfigPath r k n a ∧ (slotCpu r a).RIP ≠ pcAt 0x90

variable {r : KernelRun} {k n a : Nat}

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
