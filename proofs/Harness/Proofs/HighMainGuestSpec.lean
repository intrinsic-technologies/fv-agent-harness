import Harness.Proofs.ProcessTransportPollClockCert
import Harness.Proofs.ServiceMainSupply
import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Stable (s u : Slot.CPU) : Prop :=
  ∀ x : Word, x.toNat < 0x100166694 ∨ (0x100de79a4 ≤ x.toNat ∧ x.toNat < 0x100de7db0) →
    PhysicalMemory.read u.external x = PhysicalMemory.read s.external x

def RequestClock : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes},
    Code.Body root s key loop xs.length → At s 0x4a88 →
    Resident s.external (Code.Port.requestData.base s) xs → gpr s 13 = 1 →
    ∃ x y a : Slot.CPU, CertWalk s x ∧ CertClockCall x y a 0x4a95 ∧
      ∀ {env : Secure.Environment Slot.Mem} {b : Slot.CPU} {v : Clock.Reading},
        env.syscall a b → Clock.Response a b v →
        ∃ u, CertWalk b u ∧ Stable s u ∧ Code.Request root u key loop xs ∧
          At u (if Main.checkTime key.isSome loop.began v.ns.toNat then 0x4ab5 else 0x4bf6)

def RequestPost : Prop :=
  ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes},
    Code.Supplies root → Code.Request root s key loop xs → At s 0x4ab5 → key.isSome = true →
    ∃ u, CertWalk s u ∧ Stable s u ∧
      let result := History.check loop.history xs
      if result.2 ≠ [] ∧ result.2.length ≤ loop.remaining then
        ∃ caller, Code.Posting root caller u key (loop.booked result.1 result.2) result.2
      else Code.Rejected root u key

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
