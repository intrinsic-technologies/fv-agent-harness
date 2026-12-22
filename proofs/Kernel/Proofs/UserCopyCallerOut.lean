import Kernel.Proofs.UserCopyCallerBuffers
import Kernel.Proofs.UserCopyTrackBulk

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Direct.CopyGuard
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld}

theorem UserCopy.Bulk.callerOutC (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m true i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable (fun _ => False) true i
          (Direct.UserCopy.Bulk.user (!true) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal true x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 → HighCert.OffKey w q len.toNat) →
      RxOutAt x.regs[2] →
      HighCert.ATrackUC (CopyGuard.Entry i) w C K D J (n+1) x (Direct.UserCopy.Bulk.Result true i va q len s ret x) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.copyOutUC (P := CopyGuard.Entry i) hw m i va len
  refine ⟨n,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ out
  refine run h ?_ log slot offK kfree klow keepK keyQ out (CopyGuard.Entry.out h b)
  intro ne ok
  have buf := b ne ok
  exact ⟨buf.tree,buf.backed,buf.kernel,fun j hj dma => (buf.stable j hj dma).elim,
    buf.spill,buf.apart,buf.fixed⟩

theorem UserCopy.Bulk.callerOutS (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m true i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable (fun _ => False) true i
          (Direct.UserCopy.Bulk.user (!true) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal true x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ HighCert.ServicePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 → HighCert.OffKey w q len.toNat) →
      RxOutAt x.regs[2] →
      HighCert.ATrackUS (CopyGuard.Entry i) w C K D J (n+1) x (Direct.UserCopy.Bulk.Result true i va q len s ret x) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.copyOutUS (P := CopyGuard.Entry i) hw m i va len
  refine ⟨n,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ out
  refine run h ?_ log slot offK kfree klow keepK keyQ out (CopyGuard.Entry.out h b)
  intro ne ok
  have buf := b ne ok
  exact ⟨buf.tree,buf.backed,buf.kernel,fun j hj dma => (buf.stable j hj dma).elim,
    buf.spill,buf.apart,buf.fixed⟩

end Kernel.Proofs.Direct.SlotModel.StackCopy
