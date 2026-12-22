import Kernel.Proofs.Fetch
import X86Proofs.Step.Memory

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem bus_store_ram (m : Uart.Bus) (a : Addr) {n : Nat} (v : BitVec n) :
    (memStore m a v).ram = memStore m.ram a v := by
  unfold memStore
  generalize List.range (n / 8) = items
  induction items generalizing m with
  | nil => rfl
  | cons i items ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, (bus_put _ _ _).1]

theorem bus_store_frame {P : Addr → Prop} (m : Uart.Bus) (a : Addr) {n : Nat}
    (v : BitVec n) (h : Apart P a (n / 8)) : Frame P m.ram (memStore m a v).ram := by
  rw [bus_store_ram]
  intro p hp
  apply memStore_getElem?_of_ne
  intro i hi eq
  exact (h.sub i 1 (by decide) hi).not_mem (by decide) (eq.symm ▸ hp)

namespace BusMemory

def entries (a : Addr) {n : Nat} (v : BitVec n) : List (Addr × UInt8) :=
  (List.range (n / 8)).map fun i => (a + BitVec.ofNat 64 i, storedByte v i)

theorem stores (m : Uart.Bus) (a : Addr) {n : Nat} (v : BitVec n) :
    (memStore m a v).storesRev = (entries a v).reverse ++ m.storesRev := by
  unfold memStore entries storedByte
  generalize List.range (n / 8) = items
  induction items generalizing m with
  | nil => rfl
  | cons i items ih =>
    rw [List.foldl_cons, ih, (bus_put _ _ _).2.2.1, List.map_cons, List.reverse_cons,
      List.append_assoc]
    rfl

theorem status (m : Uart.Bus) (a : Addr) {n : Nat} (v : BitVec n) :
    (memStore m a v).status = m.status := by
  unfold memStore
  generalize List.range (n / 8) = items
  induction items generalizing m with
  | nil => rfl
  | cons i items ih => rw [List.foldl_cons, ih, (bus_put _ _ _).2.1]

theorem writes (m : Uart.Bus) (a : Addr) {n : Nat} (v : BitVec n)
    (hoff : ∀ i, i < n / 8 → ¬ Uart.page.contains (a + BitVec.ofNat 64 i)) :
    (memStore m a v).writesRev = m.writesRev := by
  have hl : ∀ i ∈ List.range (n / 8), ¬ Uart.page.contains (a + BitVec.ofNat 64 i) :=
    fun i hi => hoff i (List.mem_range.mp hi)
  unfold memStore
  generalize List.range (n / 8) = items at hl ⊢
  induction items generalizing m with
  | nil => rfl
  | cons i items ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hl j (.tail _ hj))]
    exact (bus_put _ _ _).2.2.2 (hl i (.head _))

theorem exact_log (m : Uart.Bus) (a : Addr) {n : Nat} (v : BitVec n)
    (low : a.toNat + n / 8 ≤ 2^30) :
    (memStore m a v).storesRev = (entries a v).reverse ++ m.storesRev ∧
    (memStore m a v).writesRev = m.writesRev := by
  refine ⟨stores m a v, writes m a v ?_⟩
  intro i hi h
  have hb : 2^30 ≤ Uart.page.base.toNat := by decide
  have he := addr_sum a i (by omega)
  have := h.1
  omega

theorem off_status {a : Addr} {len i : Nat} (low : a.toNat + len ≤ 2^30) (hi : i < len) :
    a + BitVec.ofNat 64 i ≠ statusPort := by
  have hb : 2^30 ≤ statusPort.toNat := by decide
  rw [Ne, addr_eq, addr_sum _ _ (by omega)]
  omega

end BusMemory

theorem Core.low_access [inst : Bindings] {s : BusCpu} (h : Core inst s)
    (l : Address_Translation) (access : Memory_Access_Type) (count : Nat)
    (hn : l.num_bytes = count) (hp : 0 < count)
    (ns : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = s.CPL)
    (lo : 0x100000 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat + count ≤ 2^30) :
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
    have ha := h.low first access lo
      (show l.linear_address.toNat < 2^30 by omega)
    have hd := h.low second access (by omega) (by omega)
    refine ⟨_, Walk.cross h.machine.cr0 pos cross ha hd, ?_⟩
    exact ⟨hid.cpl, hid.split, hid.byte, hid.writeBack⟩
  · have ht := h.low hs access lo (by omega)
    refine ⟨_, Walk.single h.machine.cr0 pos (by omega) ht, ?_⟩
    exact ⟨hid.cpl, hid.split, hid.byte, hid.writeBack⟩

instance busDataModel [inst : Bindings] : DataModel Uart.Bus where
  DataReady := Core inst
  Accessible _ m lin len := 0x100000 ≤ lin.toNat ∧
    ∀ i, i < len → (peek m.ram (lin + BitVec.ofNat 64 i)).isSome
  StoreSafe lin len := Apart BootPT.used lin len
  dataReady_cs h := h.cs
  dataReady_lma h := h.machine.lma
  dataReady_debug h := ⟨h.debug⟩
  dataReady_cpl h := by rw [h.priv]; decide
  dataReady_smrr h := h.machine.env.smrr _
  dataReady_oracle h _ := h.transfer_eq rfl rfl
  modelReady_dataReady h := h
  dataReady_of_fixedPart h eq he := h.transfer_eq eq he
  modelReady_segments h := h.seg
  modelReady_memStore lin _ v h _ safe eq he :=
    Core.transferUsed h eq (by rw [he]; exact bus_store_frame _ lin v safe)
  alignmentOff h := h.machine.align
  canonical h lin count hp hi ignore := by
    change lin.toNat + count ≤ 2^30 at hi
    exact h.machine.canonical_low lin count hp (by omega) ignore
  lass h := h.machine.lass
  accessible_present h i hi := by rw [bus_present]; exact h.2 i hi
  accessible_write a b h := ⟨h.1, fun i hi => bus_grows _ a b _ (h.2 i hi)⟩
  read_write_self m lin len b _ low i hi := by
    change lin.toNat + len ≤ 2^30 at low
    rw [bus_byte _ _ (BusMemory.off_status low hi), (bus_put _ _ _).1, peek_write,
      ite_eq_left rfl]
  read_write_offset m a p b h :=
    bus_away m a b p (fun he => h (congrArg (fun x : Addr => x.toNat % 4096) he.symm))
  translate h l access count hn hp _ ns _ cpl hi mem :=
    h.low_access l access count hn hp ns cpl mem.1 hi

end Kernel.Proofs.Direct
