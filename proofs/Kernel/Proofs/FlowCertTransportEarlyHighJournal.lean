import Kernel.Proofs.FlowCertTransportEarlyHighGuard
import Kernel.Proofs.HighCertBootMap
import Kernel.Proofs.NicBarEarlyRamfs

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

theorem Journal.offCounters {xs : List (Addr × UInt8)}
    (h : ∀ p v, (p,v) ∈ xs → p.toNat < 0x62a988 ∨ 0x62a9dc ≤ p.toNat) :
    Journal xs := by
  constructor
  · intro p v hit
    have := h p v hit
    unfold Window
    omega
  · intro p v hit
    have := h p v hit
    unfold Window
    omega

theorem Local.Kernel.Proofs.Direct.HighCertBoot.pushLog {s v : Addr}
    (stack : Inside Workspace s 8) (hs : 0x1220000 ≤ s.toNat) :
    Journal (Write.store s v).journal := by
  refine ⟨_root_.Kernel.Proofs.Direct.HighCertBoot.pushLog stack hs,Journal.avoid ?_⟩
  have := stack.1
  unfold BudgetSep
  omega

theorem Local.Kernel.Proofs.Direct.HighCertBoot.Mapping.countStore (s : Fin 16) {v : Addr} :
    Journal (Write.store (UserMap.countAddr s) v).journal := by
  refine ⟨_root_.Kernel.Proofs.Direct.HighCertBoot.Mapping.countStore s,Journal.avoid ?_⟩
  unfold BudgetSep
  rw [UserMap.count_nat]
  omega

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.copyEntry
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.copyTail
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.copyRestore
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.fillEntry
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.fillTail
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.fillRestore
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.zeroStart
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.zeroTail
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.zeroRestore
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.HighCertBoot.smallCall
end Kernel.Proofs.Direct.NetRun.Early
