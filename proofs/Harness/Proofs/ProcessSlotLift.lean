import Harness.Proofs.ProcessSlotTransport
import Harness.Proofs.ProcessServiceLaunch

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Machine
open JobChannel.Startup

theorem Agree.lifted {p : Fin 16} {home : Window.Home} {live : Window.Present}
    (base : ∀ v, Window.IsMapped live v → Window.base home v = slotByte p v)
    (known : Nat → Bool) (x : PlatformState) :
    Agree p known (lifted (Window.view home live) x.cpu) x := by
  refine ⟨⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,rfl⟩,?_⟩
  intro v hv
  have small : v < 2^64 := by
    have := hv.2.1
    unfold Window.startVA Window.extent at this
    omega
  have tn : (BitVec.ofNat 64 v).toNat = v := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  show ((Window.view home live).vaToPa (BitVec.ofNat 64 v)).bind (fun pa => x.cpu.external[pa]?) =
    PhysicalMemory.read x.cpu.external (slotByte p v)
  simp only [Window.view, hv, ite_true, Option.bind_some, tn]
  rw [← base v hv]
  rfl

theorem serviceBase (v : Nat) (hv : Window.IsMapped JobChannel.HTTPS.Agent.ServiceElf.Slot.pages v) :
    Window.base JobChannel.HTTPS.Agent.ServiceElf.Slot.home v = slotByte 0 v := by
  have small : v < 2^64 := by
    have := hv.2.1
    unfold Window.startVA Window.extent at this
    omega
  have e := JobChannel.HTTPS.Agent.ServiceElf.Slot.ProcessLaunch.phys_eq (BitVec.ofNat 64 v)
  have tn : (BitVec.ofNat 64 v).toNat = v := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  unfold JobChannel.HTTPS.Agent.ServiceElf.Slot.phys at e
  rw [tn] at e
  exact e

end Harness.Proofs.ProcessSlotTransport
