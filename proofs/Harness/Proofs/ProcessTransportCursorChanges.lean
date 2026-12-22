import Harness.Proofs.ProcessTransportCursorCalls
import Harness.Proofs.ProcessTransportCursorLift
import Harness.Proofs.ProcessTransportRecvBoundary

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open JobChannel.Startup JobChannel.Broker.Linked
open X86 X86.Machine X86.UserProcess
open X86Proofs hiding stackPtr stackTop memByte
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu ServiceFlag)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open _root_.Harness.Proofs.SpecBridge.Controller (slotChange_iff)
open Kernel.Spec.Machine (stackPtr stackTop memByte)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i n j t top : Nat} {cfg : FilterConfig}
    {z : Socket} {s u v : Slot.CPU} {f : SecureForeign}

theorem LibraryChanges.refl (f : SecureForeign) (s : Slot.CPU) (top : Nat) :
    LibraryChanges f s s top :=
  ⟨(Secure.Delta.same rfl).forRead,fun _ => .same rfl,fun _ _ => rfl⟩

theorem LibraryChanges.join (a : LibraryChanges f s u top) (b : LibraryChanges f u v top) :
    LibraryChanges f s v top :=
  ⟨a.read.join b.read,fun ne => (a.ordinary ne).join (b.ordinary ne),a.flags.then b.flags⟩

theorem LibraryChanges.ofDelta (d : Secure.Delta s u top) (flags : Secure.SameFlags s u) :
    LibraryChanges f s u top := ⟨d.forRead,fun _ => d,flags⟩

theorem LibraryChanges.sameVisit (a : Boundary r j s) (b : Boundary r j u) :
    LibraryChanges f s u top := by
  have d : Secure.Delta s u top :=
    ⟨⟨(a.change b).rights,fun x _ => a.sameRead b x⟩,fun x _ => a.sameRead b x⟩
  exact .ofDelta d (fun x _ => a.sameRead b x)

private theorem read_eq_of_backed (a b : Option UInt8)
    (x : a.isSome) (y : b.isSome) (same : a.getD 0 = b.getD 0) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem flag_eq (live : Slot.Backed s.external.ram)
    (d : Binary.Change s u Secure.dataStart top)
    (flags : ∀ a, ServiceFlag a → memByte u.external a = memByte s.external a) :
    Secure.SameFlags s u := by
  intro a ha
  have area : Slot.Area a 1 := by
    rcases ha with rfl | rfl | rfl <;> unfold Slot.Area <;> decide
  have x := (live.perms (s := s) area).1
  have y := d.read x
  have h₁ := DataModel.accessible_present x.mem 0 (by decide)
  have h₂ := DataModel.accessible_present y.mem 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h₁ h₂
  exact read_eq_of_backed _ _ h₂ h₁ (flags a ha)

theorem LibraryChanges.ofFootprint {entry : Slot.CPU}
    (effect : mbedFootprint f entry s u) (live : Slot.Backed s.external.ram) :
    LibraryChanges f s u (stackPtr entry).toNat := by
  obtain ⟨delta,flags,_⟩ := effect
  by_cases eq : f = .mbedtls_ssl_read
  · rw [ite_eq_left eq] at delta
    have read : Secure.ReadDelta s u
        (stackPtr entry).toNat :=
      ⟨(@slotChange_iff JobChannel.Broker.Linked.Binary.Slot3.profile Slot.home Slot.pages _ _ _ _).mp delta.change,delta.keep⟩
    exact ⟨read,fun ne => False.elim (ne eq),flag_eq live read.change flags⟩
  · rw [ite_eq_right eq] at delta
    have ordinary : Secure.Delta s u
        (stackPtr entry).toNat :=
      ⟨(@slotChange_iff JobChannel.Broker.Linked.Binary.Slot3.profile Slot.home Slot.pages _ _ _ _).mp delta.change,delta.keep⟩
    exact .ofDelta ordinary (flag_eq live ordinary.change flags)

theorem InLibrary.changes (pending : InLibrary r k i (k+n) f)
    (_p : Horizon r k t) (view : ViewAt r k t) (lib : TlsLibraryContractAt r t)
    (lt : k+n < t) (before : Linked r k n t cfg z s) (after : Boundary r (k+n+1) u)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (dst : u.RIP = pcAt ServiceSite.sendBlock ∨ u.RIP = pcAt ServiceSite.receiveBlock) :
    LibraryChanges f s u (stackPtr (slotCpu r (i+1))).toNat := by
  have atBio := dst.imp (after.rip.trans ·) (after.rip.trans ·)
  have effect := (pending.bio lib lt outer (serviceUser_iff.mpr before.user)
    (serviceUser_iff.mpr after.user) atBio).2.2
  have actual := LibraryChanges.ofFootprint effect (before.lifted.backed view)
  exact (LibraryChanges.sameVisit before.toBoundary before.toBoundary.lifted).join
    (actual.join (.sameVisit after.lifted after))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
