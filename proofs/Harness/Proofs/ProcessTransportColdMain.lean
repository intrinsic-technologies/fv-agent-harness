import Harness.Proofs.ProcessTransportColdSpec
import Harness.Proofs.ServiceStepsBoot

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open _root_.Harness.Spec.Headline
open JobChannel.Startup JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Slot.ProcessLaunch (ServiceGuest)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k : Nat} {s u : Slot.CPU}

theorem coldBacked {lo hi : Nat} (live : Slot.Backed s.external.ram)
    (ch : Binary.Change s u lo hi) : Slot.Backed u.external.ram := by
  intro x mapped
  have area : Slot.Area x 1 := by
    simp only [Window.IsMapped,Window.startVA,Window.extent,Slot.pages,decide_eq_true_eq] at mapped
    unfold Slot.Area
    omega
  have read := ch.read (live.perms area).1
  have ok := (OperandBytes.read read).present 0 (by decide)
  rw [← Slot.atPhys _ area]
  change (PhysicalMemory.read u.external (x + 0)).isSome at ok
  rw [show x + 0 = x from BitVec.add_zero x] at ok
  exact ok

theorem coldLoads (initial : Slot.Loads s.external.ram)
    (delta : Binary.Change s u 0x103feffb8 0x103feffc0) : Slot.Loads u.external.ram := by
  have same (x : Word) (lo : 0x100027000 ≤ x.toNat) (hi : x.toNat < 0x1013e8520) :
      PhysicalMemory.read u.external.ram (Slot.phys x) =
        PhysicalMemory.read s.external.ram (Slot.phys x) := by
    have area : Slot.Area x 1 := .inl (by omega)
    rw [← Slot.atPhys _ area, ← Slot.atPhys _ area]
    exact delta.other _ (.inl (by omega))
  constructor
  · intro x lo hi
    exact (same x lo (by omega)).trans (initial.ro x lo hi)
  · intro x lo hi
    exact (same x (by omega) (by omega)).trans (initial.data x lo hi)
  · intro x lo hi
    exact (same x (by omega) hi).trans (initial.zero x lo hi)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
