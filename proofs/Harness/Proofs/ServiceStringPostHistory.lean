import Harness.Proofs.ProcessTransportAppEntryPrefix
import Harness.Proofs.ProcessTransportCursorLift

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Spec.Headline (mbedReturn serviceUser)
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (TlsPending serviceUser_iff)
open Kernel.Spec.Machine (stackTop)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

abbrev PostAllowed (f : SecureForeign) : Prop :=
  f ∈ [.mbedtls_ssl_set_bio, .mbedtls_ssl_handshake, .mbedtls_ssl_get_verify_result,
    .mbedtls_ssl_get_peer_cert, .mbedtls_ssl_get_alpn_protocol, .mbedtls_ssl_read,
    .mbedtls_ssl_write, .mbedtls_ssl_close_notify]

def PostOrigin (r : KernelRun) (k z : Nat) : Prop :=
  k ≤ z ∧ serviceUser r z = true ∧ (slotCpu r z).RIP = pcAt 0x13f8

structure PostCall (r : KernelRun) (k i m : Nat) (f : SecureForeign) : Prop where
  later : i+1 < m
  entry : InLibrary r k i (i+1) f
  outer : ¬ CallbackSite (stackTop (slotCpu r (i+1)))
  pending : TlsPending r i (m-1)
  back : mbedReturn (slotCpu r (i+1)) (slotCpu r m)
  user : serviceUser r m = true
  region : ∀ x, i < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP
  src : (slotCpu r i).RIP ≠ pcAt 0x90

def PostSetup (r : KernelRun) (k z i : Nat) : Prop :=
  ∃ s t, AppEntry.ConfigPath r k z s ∧ PostCall r k s t .mbedtls_ssl_setup ∧
    t ≤ i ∧ CleanLow r t i

def PostBeforeHost (r : KernelRun) (k i : Nat) : Prop :=
  ∃ z, PostOrigin r k z ∧ PostSetup r k z i

inductive PostPath (r : KernelRun) (k z : Nat) : Nat → Prop where
  | config {m} (path : AppEntry.ConfigPath r k z m) : PostPath r k z m
  | setup {m} (path : PostSetup r k z m) : PostPath r k z m
  | hostname {i m} (prior : PostSetup r k z i)
      (step : PostCall r k i m .mbedtls_ssl_set_hostname) : PostPath r k z m
  | low {i m} (prior : PostPath r k z i) (le : i ≤ m)
      (clean : CleanLow r i m) : PostPath r k z m
  | call {i m f} (prior : PostPath r k z i) (allowed : PostAllowed f)
      (step : PostCall r k i m f) : PostPath r k z m

def PostHistory (r : KernelRun) (k i : Nat) : Prop :=
  ∃ z, PostOrigin r k z ∧ PostPath r k z i

variable {r : KernelRun} {k z i m : Nat} {f : SecureForeign}

theorem PostHistory.ofConfig (kz : k ≤ z) (user : serviceUser r z = true)
    (ip : (slotCpu r z).RIP = pcAt 0x13f8)
    (path : AppEntry.ConfigPath r k z i) : PostHistory r k i :=
  ⟨z, ⟨kz, user, ip⟩, .config path⟩

theorem PostBeforeHost.setup (path : AppEntry.SetupPrefix r k i) (later : i+1 < m)
    (entry : InLibrary r k i (i+1) .mbedtls_ssl_setup)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (pending : TlsPending r i (m-1))
    (back : mbedReturn (slotCpu r (i+1)) (slotCpu r m))
    (user : serviceUser r m = true)
    (region : ∀ x, i < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)
    (src : (slotCpu r i).RIP ≠ pcAt 0x90) : PostBeforeHost r k m := by
  obtain ⟨z, kz, _, uz, ip, calls, _⟩ := path
  exact ⟨z, ⟨kz, uz, ip⟩, i, m, calls,
    ⟨later, entry, outer, pending, back, user, region, src⟩, Nat.le_refl _, CleanLow.empty⟩

theorem PostBeforeHost.low (prior : PostBeforeHost r k i) (le : i ≤ m)
    (gap : CleanLow r i m) : PostBeforeHost r k m := by
  obtain ⟨z, origin, s, t, config, step, ti, clean⟩ := prior
  exact ⟨z, origin, s, t, config, step, Nat.le_trans ti le, clean.join gap⟩

theorem PostBeforeHost.history (prior : PostBeforeHost r k i) : PostHistory r k i := by
  obtain ⟨z, origin, setup⟩ := prior
  exact ⟨z, origin, .setup setup⟩

theorem PostHistory.hostname (prior : PostBeforeHost r k i) (later : i+1 < m)
    (entry : InLibrary r k i (i+1) .mbedtls_ssl_set_hostname)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (pending : TlsPending r i (m-1))
    (back : mbedReturn (slotCpu r (i+1)) (slotCpu r m))
    (user : serviceUser r m = true)
    (region : ∀ x, i < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)
    (src : (slotCpu r i).RIP ≠ pcAt 0x90) : PostHistory r k m := by
  obtain ⟨z, origin, setup⟩ := prior
  exact ⟨z, origin, .hostname setup ⟨later, entry, outer, pending, back, user, region, src⟩⟩

theorem PostHistory.low (prior : PostHistory r k i) (le : i ≤ m)
    (gap : CleanLow r i m) : PostHistory r k m := by
  obtain ⟨z, origin, path⟩ := prior
  exact ⟨z, origin, .low path le gap⟩

theorem PostHistory.call (prior : PostHistory r k i) (later : i+1 < m)
    (allowed : PostAllowed f) (entry : InLibrary r k i (i+1) f)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (pending : TlsPending r i (m-1))
    (back : mbedReturn (slotCpu r (i+1)) (slotCpu r m))
    (user : serviceUser r m = true)
    (region : ∀ x, i < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)
    (src : (slotCpu r i).RIP ≠ pcAt 0x90) : PostHistory r k m := by
  obtain ⟨z, origin, path⟩ := prior
  exact ⟨z, origin, .call path allowed ⟨later, entry, outer, pending, back, user, region, src⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
