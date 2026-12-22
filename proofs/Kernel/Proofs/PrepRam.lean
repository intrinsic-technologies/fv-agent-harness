import Kernel.Proofs.PrepRamFetch
import Kernel.Proofs.BusMemoryWords
import X86Proofs.Step.StackModel

namespace Kernel.Proofs.Direct.PrepRam
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem store_frame {P : Addr → Prop} (m : Ram) (a : Addr) {n : Nat}
    (v : BitVec n) (h : Apart P a (n / 8)) : Frame P m (memStore m a v) := by
  intro p hp
  apply memStore_getElem?_of_ne
  intro i hi eq
  exact (h.sub i 1 (by decide) hi).not_mem (by decide) (eq.symm ▸ hp)

theorem Core.ram_access [inst : Bindings] {s : RamState} (h : Core inst s)
    (l : Address_Translation) (access : Memory_Access_Type) (count : Nat)
    (hn : l.num_bytes = count) (hp : 0 < count)
    (ns : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = s.CPL)
    (lo : 4096 ≤ l.linear_address.toNat ∧
      (l.linear_address.toNat + count ≤ 0xa0000 ∨ 0x100000 ≤ l.linear_address.toNat))
    (hi : l.linear_address.toNat + count ≤ 2^30) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l access).run s = (.ok p,s) ∧
      IdentityAccess p l.linear_address count := by
  have hc := cpl.trans h.priv
  have hid := identityAccess_dataPhysical l count hn (by rw [hc]; decide)
  have hs : Walk.Supervisor l := Walk.Supervisor.of_cpl hc ns
  have pos : 0 < l.num_bytes := by omega
  unfold dataPhysical at hid
  split at hid
  · rename_i cross
    have hb : (secondPageAccess l).linear_address.toNat =
        l.linear_address.toNat + (4096 - l.linear_address.toNat % 4096) := by
      change (BitVec.add l.linear_address (BitVec.ofInt 64 (pageHeadBytes l.linear_address))).toNat = _
      rw [pageHeadBytes_eq, BitVec.ofInt_natCast]
      exact addr_sum l.linear_address (4096 - l.linear_address.toNat % 4096) (by omega)
    have first : Walk.Supervisor (firstPageAccess l) := Walk.Supervisor.of_cpl hc ns
    have second : Walk.Supervisor (secondPageAccess l) := Walk.Supervisor.of_cpl hc ns
    have ha := identity h.machine h.root h.tables first access lo.1
      (show l.linear_address.toNat < 0xa0000 ∨ 0x100000 ≤ l.linear_address.toNat by omega)
      (show l.linear_address.toNat < 2^30 by omega)
    have hd := identity h.machine h.root h.tables second access (by omega) (by omega) (by omega)
    refine ⟨_, Walk.cross h.machine.cr0 pos cross ha hd, ?_⟩
    exact ⟨hid.cpl, hid.split, hid.byte, hid.writeBack⟩
  · have ht := identity h.machine h.root h.tables hs access lo.1 (by omega) (by omega)
    refine ⟨_, Walk.single h.machine.cr0 pos (by omega) ht, ?_⟩
    exact ⟨hid.cpl, hid.split, hid.byte, hid.writeBack⟩

theorem Core.low_access [inst : Bindings] {s : RamState} (h : Core inst s)
    (l : Address_Translation) (access : Memory_Access_Type) (count : Nat)
    (hn : l.num_bytes = count) (hp : 0 < count)
    (ns : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = s.CPL)
    (lo : 0x100000 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat + count ≤ 2^30) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l access).run s = (.ok p,s) ∧
      IdentityAccess p l.linear_address count :=
  h.ram_access l access count hn hp ns cpl ⟨by omega,.inr lo⟩ hi

scoped instance (priority := high) ramDataModel [inst : Bindings] : DataModel Ram where
  DataReady := Core inst
  Accessible _ m lin len := (4096 ≤ lin.toNat ∧ (lin.toNat + len ≤ 0xa0000 ∨ 0x100000 ≤ lin.toNat)) ∧
    ∀ i, i < len → (peek m (lin + BitVec.ofNat 64 i)).isSome
  StoreSafe lin len := Apart BootPT.used lin len
  dataReady_cs h := h.cs ▸ kcs_flat
  dataReady_lma h := h.machine.lma
  dataReady_debug h := ⟨h.debug⟩
  dataReady_cpl h := by rw [h.priv]; decide
  dataReady_smrr h := h.machine.env.smrr _
  dataReady_oracle h _ := h.transfer_eq rfl rfl
  modelReady_dataReady h := h
  dataReady_of_fixedPart h eq he := h.transfer_eq eq he
  modelReady_segments h := h.seg
  modelReady_memStore lin _ v h _ safe eq he :=
    Core.transferUsed h eq (by rw [he]; exact store_frame _ lin v safe)
  alignmentOff h := h.machine.align
  canonical h lin count hp hi ignore := by
    change lin.toNat + count ≤ 2^30 at hi
    exact h.machine.canonical_low lin count hp (by omega) ignore
  lass h := h.machine.lass
  accessible_present h := h.2
  accessible_write a b h := ⟨h.1, fun i hi => MemoryLayout.write_present _ a _ b (h.2 i hi)⟩
  read_write_self m lin len b _ _ i _ := by
    change peek (PhysicalMemory.write m _ b) _ = _
    rw [peek_write,ite_eq_left rfl]
  read_write_offset m a p b h := by
    change peek (PhysicalMemory.write m a b) p = peek m p
    rw [peek_write, ite_eq_right (fun e => h (congrArg (fun x : Addr => x.toNat % 4096) e))]
  translate h l access count hn hp _ ns _ cpl hi mem :=
    h.ram_access l access count hn hp ns cpl mem.1 hi

scoped instance (priority := high) ramStackModel [inst : Bindings] : StackModel Ram where
  modelReady_stack h := h.stack
  dataReady_cet h := by
    change Core inst _ at h
    rw [h.machine.cr4]
    exact ⟨rfl⟩
  translateStack h l n count pos le shadow implicitMode cpl low acc := by
    change Core inst _ at h
    apply DataModel.translate h l .Memory_Write n count pos le shadow implicitMode _ low acc
    rw [cpl,h.cs,h.priv]; rfl

end Kernel.Proofs.Direct.PrepRam
