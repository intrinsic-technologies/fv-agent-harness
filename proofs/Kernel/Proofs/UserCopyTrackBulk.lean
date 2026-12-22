import Kernel.Proofs.UserCopyTrackReplay

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem UserCopy.Bulk.copyInRestP {w : InitialWorld} (hw : valid w) (m : Ram)
    (i : Fin 16) (va len : Addr) :
    type_of% (UserCopy.Bulk.copyRestTameP hw m false i va len) :=
  UserCopy.Bulk.copyRestTameP hw m false i va len

tamex_read SlotModel.StackCopy.UserCopy.Bulk.copyInRestP
tames_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInRestP
copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInRestP
copyu_read SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInRestP

variable {P : View → Prop} {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n : Nat} {x : View} {Q R : View → Prop}

theorem SCert.headUX (h : SCert 1 x Q) (away : ∀ p, K p → ¬ KStack p)
    (rx : x.pc ≠ FsRun.lm.rxCopyEntryPc) (mark : CopySite P x)
    (next : ∀ y, Q y → HighCert.ATrackUX P w C K D J n y R) : HighCert.ATrackUX P w C K D J (n+1) x R := by
  cases h with
  | issue site eq g safe tm rest =>
    refine .issue site eq g (fun sm p v mem hk => away p hk (safe sm p v mem)) ⟨⟨tm,fun hit => rx (eq.trans hit)⟩,mark⟩ ?_
    intro sample
    cases rest sample with
    | done q => exact next _ q

theorem SCert.headUC (h : SCert 1 x Q) (away : ∀ p, K p → ¬ KStack p)
    (rx : RxSiteAt x.pc x) (mark : CopySite P x)
    (next : ∀ y, Q y → HighCert.ATrackUC P w C K D J n y R) : HighCert.ATrackUC P w C K D J (n+1) x R := by
  cases h with
  | issue site eq g safe tm rest =>
    refine .issue site eq g (fun sm p v mem hk => away p hk (safe sm p v mem)) ⟨⟨tm,eq ▸ rx⟩,mark⟩ ?_
    intro sample
    cases rest sample with
    | done q => exact next _ q

theorem SCert.headUS (h : SCert 1 x Q) (away : ∀ p, K p → ¬ KStack p)
    (rx : RxSiteAt x.pc x) (mark : CopySite P x)
    (next : ∀ y, Q y → HighCert.ATrackUS P w C K D J n y R) : HighCert.ATrackUS P w C K D J (n+1) x R := by
  cases h with
  | issue site eq g safe tm rest =>
    refine .issue site eq g (fun sm p v mem hk => away p hk (safe sm p v mem)) ⟨⟨tm,eq ▸ rx⟩,mark⟩ ?_
    intro sample
    cases rest sample with
    | done q => exact next _ q

theorem UserCopy.Bulk.copyOutUC (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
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
      RxOutAt x.regs[2] → P x →
      HighCert.ATrackUC P w C K D J (n+1) x (Direct.UserCopy.Bulk.Result true i va q len s ret x) := by
  obtain ⟨n,run⟩ := StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutX (P := P) hw m i va len
  refine ⟨n,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ out marked
  have lo := h.lo
  have hi := h.hi
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  refine SCert.headUC (UserCopy.pushK (Direct.UserCopy.saveSites (Direct.UserCopy.Bulk.kind true))
    (entry_skip _) h.pc sp h.upper (by omega) (by omega)) kfree (.inr out)
      ⟨by rw [h.pc]; decide, fun _ => marked⟩ ?_
  rintro y ⟨sample,rfl⟩
  exact (run h b log slot offK kfree klow keepK keyQ sample).toC

theorem UserCopy.Bulk.copyOutUS (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m true i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D true i
          (Direct.UserCopy.Bulk.user (!true) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal true x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ HighCert.ServicePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 → HighCert.OffKey w q len.toNat) →
      RxOutAt x.regs[2] → P x →
      HighCert.ATrackUS P w C K D J (n+1) x (Direct.UserCopy.Bulk.Result true i va q len s ret x) := by
  obtain ⟨n,run⟩ := StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutX (P := P) hw m i va len
  refine ⟨n,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ out marked
  have lo := h.lo
  have hi := h.hi
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  refine SCert.headUS (UserCopy.pushK (Direct.UserCopy.saveSites (Direct.UserCopy.Bulk.kind true))
    (entry_skip _) h.pc sp h.upper (by omega) (by omega)) kfree (.inr out)
      ⟨by rw [h.pc]; decide, fun _ => marked⟩ ?_
  rintro y ⟨sample,rfl⟩
  exact (run h b log slot offK kfree klow keepK keyQ sample)

theorem UserCopy.Bulk.copyInUX (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m false i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m false i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D false i
          (Direct.UserCopy.Bulk.user (!false) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m false i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal false x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m false i va len = 0 → HighCert.OffKey w q len.toNat) →
      P x →
      HighCert.ATrackUX P w C K D J n x (Direct.UserCopy.Bulk.Result false i va q len s ret x) := by
  obtain ⟨n,run⟩ := StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInRestP (P := P) hw m i va len
  refine ⟨n+1,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ marked
  have lo := h.lo
  have hi := h.hi
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  refine SCert.headUX (UserCopy.pushK (Direct.UserCopy.saveSites (Direct.UserCopy.Bulk.kind false))
    (entry_skip _) h.pc sp h.upper (by omega) (by omega)) kfree (by rw [h.pc]; decide)
      ⟨by rw [h.pc]; decide, fun _ => marked⟩ ?_
  rintro y ⟨sample,rfl⟩
  exact (run h b log slot offK kfree klow keepK keyQ sample)

theorem UserCopy.Bulk.copyInUS (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m false i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m false i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D false i
          (Direct.UserCopy.Bulk.user (!false) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m false i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal false x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ HighCert.ServicePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m false i va len = 0 → HighCert.OffKey w q len.toNat) →
      P x →
      HighCert.ATrackUS P w C K D J n x (Direct.UserCopy.Bulk.Result false i va q len s ret x) := by
  obtain ⟨n,run⟩ := StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInRestP (P := P) hw m i va len
  refine ⟨n+1,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ marked
  have lo := h.lo
  have hi := h.hi
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  refine SCert.headUS (UserCopy.pushK (Direct.UserCopy.saveSites (Direct.UserCopy.Bulk.kind false))
    (entry_skip _) h.pc sp h.upper (by omega) (by omega)) kfree (.inl (by rw [h.pc]; decide))
      ⟨by rw [h.pc]; decide, fun _ => marked⟩ ?_
  rintro y ⟨sample,rfl⟩
  exact (run h b log slot offK kfree klow keepK keyQ sample)

end Kernel.Proofs.Direct.SlotModel.StackCopy
