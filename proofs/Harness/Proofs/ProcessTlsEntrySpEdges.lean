import Harness.Proofs.ProcessTlsEntrySpObservation

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.TlsEntrySp
open JobChannel.Startup (pcAt)
open Kernel.Spec.Guarantees.ProcessView (User)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i off : Nat} {s u : Slot.CPU}

theorem Observation.afterArenaWithSetup {k : Nat} (call : Call r i)
    (bank : ∀ f : SecureForeign, serviceArrival r i f.pc = true →
      QueueProof.ApplicationBank f (slotCpu r (i+1)))
    (first : Kernel.Spec.Guarantees.FirstUser r.state k) (arena : ArenaBefore r k i)
    (prior : ∀ f : SecureForeign, serviceArrival r i f.pc = true →
      f = .mbedtls_ssl_setup → AppEntry.SetupPrefix r k i)
    (post : ∀ f : SecureForeign, serviceArrival r i f.pc = true →
      (PostAllowed f ∨ f = .mbedtls_ssl_free) → PostHistory r k i)
    (setter : serviceArrival r i SecureForeign.mbedtls_ssl_set_hostname.pc = true →
      PostBeforeHost r k i)
    (free : serviceArrival r i SecureForeign.mbedtls_ssl_free.pc = true →
      (slotCpu r i).RIP = pcAt 0x1887) :
    Observation r i := by
  intro k' j f site
  have same : k = k' := first.unique site.first
  subst k'
  refine ⟨call,bank f site.entry,arena.required,prior f site.entry,
    post f site.entry,?_,?_⟩
  · rintro rfl
    exact setter site.entry
  · rintro rfl
    exact free site.entry

theorem Observation.notSetup (dest : Boundary r (i+1) s) (ip : s.RIP = pcAt off)
    (different : pcAt off ≠ pcAt SecureForeign.mbedtls_ssl_setup.pc := by decide) :
    serviceArrival r i SecureForeign.mbedtls_ssl_setup.pc ≠ true := by
  intro hit
  exact different (ip.symm.trans (dest.agree.regs.rip.trans (arrival_iff.mp hit).2.2))

theorem Observation.afterArena {k : Nat} (call : Call r i)
    (bank : ∀ f : SecureForeign, serviceArrival r i f.pc = true →
      QueueProof.ApplicationBank f (slotCpu r (i+1)))
    (first : Kernel.Spec.Guarantees.FirstUser r.state k) (arena : ArenaBefore r k i)
    (miss : serviceArrival r i SecureForeign.mbedtls_ssl_setup.pc ≠ true)
    (post : ∀ f : SecureForeign, serviceArrival r i f.pc = true →
      (PostAllowed f ∨ f = .mbedtls_ssl_free) → PostHistory r k i)
    (setter : serviceArrival r i SecureForeign.mbedtls_ssl_set_hostname.pc = true →
      PostBeforeHost r k i)
    (free : serviceArrival r i SecureForeign.mbedtls_ssl_free.pc = true →
      (slotCpu r i).RIP = pcAt 0x1887) :
    Observation r i := by
  intro k' j f site
  refine Observation.afterArenaWithSetup call bank first arena ?_ post setter free site
  intro g hit eq
  subst g
  exact (miss hit).elim

theorem Observation.afterPost {k : Nat} (call : Call r i)
    (bank : ∀ f : SecureForeign, serviceArrival r i f.pc = true →
      QueueProof.ApplicationBank f (slotCpu r (i+1)))
    (first : Kernel.Spec.Guarantees.FirstUser r.state k) (arena : ArenaBefore r k i)
    (history : PostHistory r k i) (dest : Boundary r (i+1) s) (ip : s.RIP = pcAt off)
    (other : pcAt off ≠ pcAt SecureForeign.mbedtls_ssl_setup.pc ∧
      pcAt off ≠ pcAt SecureForeign.mbedtls_ssl_set_hostname.pc ∧
      pcAt off ≠ pcAt SecureForeign.mbedtls_ssl_free.pc := by decide) :
    Observation r i := by
  intro k' j f site
  refine Observation.afterArena call bank first arena (Observation.notSetup dest ip other.1)
    (fun _ _ _ => history) ?_ ?_ site
  · intro hit
    exact (other.2.1 (ip.symm.trans (dest.agree.regs.rip.trans (arrival_iff.mp hit).2.2))).elim
  · intro hit
    exact (other.2.2 (ip.symm.trans (dest.agree.regs.rip.trans (arrival_iff.mp hit).2.2))).elim

theorem Observation.exempt (call : Call r i)
    (bank : ∀ f : SecureForeign, serviceArrival r i f.pc = true →
      QueueProof.ApplicationBank f (slotCpu r (i+1)))
    (init : ∀ f : SecureForeign, serviceArrival r i f.pc = true →
      f ∈ [.mbedtls_memory_buffer_alloc_init,.mbedtls_ssl_init,
        .mbedtls_ssl_config_init,.mbedtls_x509_crt_init]) :
    Observation r i := by
  intro k j f site
  have member := init f site.entry
  have outside : ¬ (PostAllowed f ∨ f = .mbedtls_ssl_free) ∧
      f ≠ .mbedtls_ssl_set_hostname ∧ f ≠ .mbedtls_ssl_free := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide
  refine ⟨call,bank f site.entry,?_,?_,fun h => (outside.1 h).elim,
    fun h => (outside.2.1 h).elim,fun h => (outside.2.2 h).elim⟩
  · intro arena stream config roots
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with eq | eq | eq | eq
    · exact (arena eq).elim
    · exact (stream eq).elim
    · exact (config eq).elim
    · exact (roots eq).elim
  · intro eq
    subst f
    simp at member

private theorem libraryOffset (f : SecureForeign) (tls : f.transport = false) :
    0x100004c6e ≤ (pcAt f.pc).toNat := by
  revert tls
  cases f <;> decide

theorem Observation.physical (low : (r.state (i+1)).cpu.RIP.toNat < 0x100004c6e) :
    Observation r i := by
  intro k j f site
  have ip : (r.state (i+1)).cpu.RIP = pcAt f.pc := (arrival_iff.mp site.entry).2.2
  rw [ip] at low
  exact (Nat.not_lt_of_ge (libraryOffset f site.args.1) low).elim

theorem Observation.low (dest : Boundary r (i+1) s) (low : s.RIP.toNat < 0x100004c6e) :
    Observation r i :=
  Observation.physical (r := r) (i := i) (by rw [← dest.agree.regs.rip]; exact low)

theorem Observation.offset (dest : Boundary r (i+1) s) (ip : s.RIP = pcAt off)
    (low : off < 0x4c6e := by decide) : Observation r i := by
  apply Observation.low dest
  rw [ip]
  change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 off).toNat < 0x100004c6e
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
  omega

theorem Observation.next (dest : Boundary r (i+1) s) (step : CertStep s u) :
    Observation r i := by
  obtain ⟨_,ip,_,_,_,low,_⟩ := step.certified
  exact Observation.offset dest ip low

theorem Observation.walk (dest : Boundary r (i+1) s) (tail : CertWalk s u)
    (last : Boundary r (i+1) u → Observation r i) : Observation r i := by
  cases tail with
  | nil => exact last dest
  | cons step _ => exact Observation.next dest step

end JobChannel.HTTPS.Agent.ServiceElf.Transport.TlsEntrySp
