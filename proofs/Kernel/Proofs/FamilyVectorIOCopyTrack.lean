import Kernel.Proofs.FamilyVectorIOCopyRun
import Kernel.Proofs.SlotStackCopy
import Kernel.Proofs.SysTransitionReadStores

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {i : Fin 16} {t ret : Addr} {x y : View}
variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat} {Q : View → Prop}

theorem dropWorkspace (h : HighCert.ATrackT C K D (fun a v => Workspace a ∨ J a v) n y Q) :
    HighCert.ATrackT C K D J n y Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tame _ ih => exact .issue site ip g st tame ih
  | memory site priv ip g jr st tame _ ih =>
    exact .memory site priv ip g (fun s p v mem nw => (jr s p v mem nw).resolve_left nw) st tame ih

theorem copyTrack (h : Caller t ret x) (env : Env i t x) (small : x.regs[1].toNat ≤ 16) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {y : View}, AtCopy t x y →
      (C → i ≠ 0) →
      (C → ∀ k, k < (x.regs[1] <<< 4).toNat →
        ¬ Kernel.Spec.PageTable.privatePage.contains (t+64 + bump k)) →
      (∀ p, K p → ¬ StackCopy.KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ k, k < (x.regs[1] <<< 4).toNat → ¬ K (t+64 + bump k)) →
      HighCert.ATrackT C K D J n y
        (Direct.UserCopy.Bulk.Result false i x.regs[2] (t+64) (x.regs[1] <<< 4) (t-16) 0x2028ff y) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTame x.ram false i x.regs[2] (x.regs[1] <<< 4)
  refine ⟨n,?_⟩
  intro C K D J y a priv pp kfree klow kbuf
  have low := copyLow h env a small
  have dst : Direct.UserCopy.Bulk.user (!false) y = t+64 := by
    simp [Direct.UserCopy.Bulk.user,a.dst]
  apply dropWorkspace
  refine run (copyRequest h env a) ?_ ?_ priv pp kfree klow kbuf
  · intro _ _
    rw [dst]
    exact low.buffers D false
  · intro _ _
    exact low.journal (fun e => absurd e (by decide))

theorem copyAvoids (env : Env i t x) (small : x.regs[1].toNat ≤ 16) :
    ∀ k, k < (x.regs[1] <<< 4).toNat → ¬ SysTransition.ParkKeep (t+64 + bump k) := by
  intro k hk keep
  have len := shiftLen small
  have := env.lo
  have := env.hi
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have bk : (t+64 + bump k).toNat = t.toNat+64+k := by
    rw [show bump k = BitVec.ofNat 64 k from rfl,addr_sum _ _ (by omega),b64]
  have b := keep.bounds
  omega

end Kernel.Proofs.Direct.SlotModel.VectorIO
