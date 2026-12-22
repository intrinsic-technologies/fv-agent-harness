import Harness.Proofs.HighMainStable
import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.ProcessScrubEvidence

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ProtectedRequestClock : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes},
    Code.Body root s key loop xs.length → At s 0x4a88 →
    Resident s.external (Code.Port.requestData.base s) xs → gpr s 13 = 1 →
    ∃ x y a : Slot.CPU, ProtectedWalk s a ∧ CertClockCall x y a 0x4a95 ∧
      Launch.Machine.srcEnd + 48 ≤ (stackPtr x).toNat ∧
      ∀ {env : Secure.Environment Slot.Mem} {b : Slot.CPU} {v : Clock.Reading},
        env.syscall a b → Clock.Response a b v →
        ∃ u, ProtectedWalk b u ∧ Stable s u ∧ Code.Request root u key loop xs ∧
          At u (if Main.checkTime key.isSome loop.began v.ns.toNat then 0x4ab5 else 0x4bf6)

def ProtectedRequestPost : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes},
    Code.Supplies root → Code.Request root s key loop xs → At s 0x4ab5 → key.isSome = true →
    ∃ u, Stable s u ∧
      let result := History.check loop.history xs
      if result.2 ≠ [] ∧ result.2.length ≤ loop.remaining then
        ∃ caller x, ProtectedWalk s x ∧ Stable s x ∧ CertStep x u ∧
          ProtectedWrite x u ∧
          Code.Posting root caller u key (loop.booked result.1 result.2) result.2
      else ProtectedWalk s u ∧ Code.Rejected root u key

variable {s u : Slot.CPU}

private theorem Stable.buffer (h : Stable s u) (a : Word) (n : Nat)
    (bound : a.toNat + n ≤ 0x100166694)
    (prior : Resident s.external a (List.replicate n 0)) :
    Resident u.external a (List.replicate n 0) := by
  apply prior.kept (n := n) (by simp)
  intro i hi
  apply h
  left
  rw [History.Machine.addr a i (by omega)]
  omega

theorem Stable.scratch (h : Stable s u) (prior : _root_.Harness.Proofs.ProcessScrub.Scratch s) :
    _root_.Harness.Proofs.ProcessScrub.Scratch u :=
  ⟨h.buffer _root_.Harness.Spec.ServiceSecurity.inBuf 16396 (by decide) prior.1,
    h.buffer _root_.Harness.Spec.ServiceSecurity.lineBuf 8193 (by decide) prior.2.1,
    fun i hi => (h (bump Secure.arenaAddr i)
      (.inl (Nat.lt_of_lt_of_le (Code.arenaAddress hi) (by decide)))).trans (prior.2.2 i hi)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
