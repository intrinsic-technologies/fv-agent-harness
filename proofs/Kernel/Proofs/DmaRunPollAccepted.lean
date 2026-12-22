import Kernel.Proofs.DmaRunPolling
import Kernel.Proofs.NicAdminValidate

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open NicAdmin (slot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : PlatformState} {h : Nat} {m : Ram} {d : Ena.Device}

theorem Answer.accepted (ans : Answer h d m) (small : h < 13)
    (ok : NicAdmin.Accepted m (bump (slot h)) h) :
    d.adminHead = h + 1 ∧ d.ctrl.failed = false ∧ d.ctrl.adminTail = none := by
  obtain ⟨_,hdr⟩ := ans
  exact ⟨hdr.head,NicAdmin.reply_clean hdr small ok,hdr.tail⟩

theorem Polling.accepted (p : Polling h x) (ok : NicAdmin.Accepted x.cpu.external (bump (slot h)) h) :
    x.nic.dev.adminHead = h+1 ∧ x.nic.dev.ctrl.failed = false ∧
    x.nic.dev.ctrl.adminTail = none := by
  have done := p.poll.hit (by rw [ok.flags]; decide)
  exact done.accepted p.small ok

end Kernel.Proofs.Direct.DmaRun
