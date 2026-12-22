import Harness.Proofs.ProcessSlotService
import Harness.Proofs.ProcessTransportCursorLaunch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline
open Slot.ProcessLaunch (ServiceStartup ServiceGuest)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def GuestCursor : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ServiceStartup →
    r.world.elfService = ServiceElf.image →
    WireFromTls r t ∨
      (k < t ∧ FirstUser r.state k ∧ ∃ s, ServiceGuest r k s ∧
        (∀ cfg, Linked r k 0 t cfg {} s) ∧ GlobalAccess s ∧ SocketAt s {})

theorem Horizon.guestStart {r : KernelRun} {k t : Nat} (p : Horizon r k t)
    (start : ServiceStartup) (elf : r.world.elfService = ServiceElf.image) :
    WireFromTls r t ∨
      (k < t ∧ FirstUser r.state k ∧ ∃ s, ServiceGuest r k s ∧
        (∀ cfg, Linked r k 0 t cfg {} s) ∧ GlobalAccess s ∧ SocketAt s {}) := by
  rcases p.start with done | ⟨lt,first⟩
  · exact .inl done
  have initial := start elf first
  obtain ⟨s,guest⟩ := initial.guest
  have boundary : Boundary r k s :=
    ⟨initial.visit.1,initial.clear,initial.root,initial.mapped,guest.agree _⟩
  have le := Nat.le_of_lt lt
  exact .inr ⟨lt,first,s,guest,fun cfg => ⟨boundary,.initial p.frames le first.2 cfg,le⟩,
    .backed guest.installed.live,.initial guest.loads⟩

theorem guestCursor : GuestCursor := @Horizon.guestStart

end JobChannel.HTTPS.Agent.ServiceElf.Transport
