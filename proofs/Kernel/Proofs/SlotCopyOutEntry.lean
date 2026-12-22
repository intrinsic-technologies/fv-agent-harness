import Kernel.Proofs.SlotCopyRxCheck
import Kernel.Proofs.NicAdminMacTrackRxSource

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n : Nat} {x : View} {Q R : View → Prop}

theorem SCert.headC (h : SCert 1 x Q) (away : ∀ p, K p → ¬ KStack p) (out : RxOutAt x.regs[2])
    (next : ∀ y, Q y → HighCert.ATrackC w C K D J n y R) : HighCert.ATrackC w C K D J (n+1) x R := by
  cases h with
  | issue site eq g safe tm rest =>
    refine .issue site eq g (fun sm p v mem hk => away p hk (safe sm p v mem)) ⟨tm,.inr out⟩ ?_
    intro sample
    cases rest sample with
    | done q => exact next _ q

namespace UserCopy
variable {s : Addr}

theorem pushK {entry : Addr} (sites : Direct.UserCopy.SaveSites entry)
    (skip : entry ≠ KernelLinkMap.pinned.execCloexecPc) (pc : x.pc = entry)
    (sp : x.regs[4] = s + 48) (stack : Inside Workspace s 56) (lo : 0x1220000 ≤ s.toNat)
    (hi : s.toNat + 56 ≤ 0x1240000) :
    SCert 1 x (fun y => ∃ sample, y = UserCopy.afterPush x sample) := by
  have bound := stack.1
  refine SCert.issue (UserCopy.pushBP sites) pc ?_ (fun _ => ?_) (tame_pc skip mxField_rfl)
    (fun sample => .done ⟨sample,rfl⟩)
  · try s_norm []
    simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 40 8 (by decide)
  · try s_norm []
    in_stack [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end UserCopy

theorem UserCopy.Bulk.copyOutEntry (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m true i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D true i
          (Direct.UserCopy.Bulk.user (!true) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal true x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 → HighCert.OffKey w q len.toNat) →
      RxOutAt x.regs[2] →
      HighCert.ATrackC w C K D J (n+1) x (Direct.UserCopy.Bulk.Result true i va q len s ret x) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.copyOutX hw m i va len
  refine ⟨n,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ out
  have lo := h.lo
  have hi := h.hi
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  refine SCert.headC (UserCopy.pushK (Direct.UserCopy.saveSites (Direct.UserCopy.Bulk.kind true))
    (entry_skip _) h.pc sp h.upper (by omega) (by omega)) kfree out ?_
  rintro y ⟨sample,rfl⟩
  exact (run h b log slot offK kfree klow keepK keyQ sample).toC

end Kernel.Proofs.Direct.SlotModel.StackCopy
