import Kernel.Proofs.SlotSupervisorBranch
import Kernel.Proofs.UcWalkSlots

namespace Kernel.Proofs.Direct.SlotUc

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
open Walk

structure Path (m : Ram) (cr3 v p : Addr) : Prop where
  root : cr3.toNat % 4096 = 0
  levels : ∃ a b c d,
    WordAt m (slot cr3 (index v 39)) a ∧ SlotSupervisor.parent a ∧
    WordAt m (slot a (index v 30)) b ∧ Walk.control b ∧
    WordAt m (slot b (index v 21)) c ∧ Walk.control c ∧
    WordAt m (slot c (index v 12)) d ∧ UcWalk.leaf d ∧
    target d v = p ∧
    (slot cr3 (index v 39)).toNat + 8 ≤ statusPort.toNat ∧
    (slot a (index v 30)).toNat + 8 ≤ statusPort.toNat ∧
    (slot b (index v 21)).toNat + 8 ≤ statusPort.toNat ∧
    (slot c (index v 12)).toNat + 8 ≤ statusPort.toNat

theorem Path.of_boot {m : Ram} {root v p : Addr} (h : UcWalk.Path m root v p) :
    Path m root v p := by
  obtain ⟨hr,a,b,c,d,ha,ca,rest⟩ := h
  exact ⟨hr,a,b,c,d,ha,⟨ca.1,.inl ca.2⟩,rest⟩

end Kernel.Proofs.Direct.SlotUc
