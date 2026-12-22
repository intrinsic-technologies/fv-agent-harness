import Kernel.Proofs.BusMemoryWords

namespace Kernel.Proofs.Direct.BusMemory
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86.Machine.Bindings.PhysicalAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure High (linear physical : Addr) (len : Nat) : Prop where
  lo : 2^32 ≤ physical.toNat
  hi : physical.toNat + len ≤ 2^38
  offset : linear.toNat = 0xffff800000000000 + physical.toNat

namespace High

variable {a p : Addr} {len n : Nat}

theorem byte (h : High a p len) {i : Nat} (hi : i < len) :
    2^32 ≤ (p + BitVec.ofNat 64 i).toNat ∧ (p + BitVec.ofNat 64 i).toNat < 2^38 := by
  obtain ⟨lo, bound, _⟩ := h
  rw [addr_sum _ _ (by omega)]
  omega

theorem sub (h : High a p len) (i k : Nat) (hs : i + k ≤ len) :
    High (a + BitVec.ofNat 64 i) (p + BitVec.ofNat 64 i) k := by
  obtain ⟨lo, bound, off⟩ := h
  have hp := addr_sum p i (by omega)
  have ha := addr_sum a i (by omega)
  exact ⟨by omega, by omega, by omega⟩

theorem off_uart (h : High a p len) (i : Nat) (hi : i < len) :
    ¬ Uart.page.contains (p + BitVec.ofNat 64 i) := by
  have upper : Uart.page.base.toNat + Uart.page.size ≤ 2^32 := by decide
  exact fun hx => Nat.not_lt_of_ge (Nat.le_trans upper (h.byte hi).1) hx.2

theorem off_status (h : High a p len) (i : Nat) (hi : i < len) :
    p + BitVec.ofNat 64 i ≠ statusPort := by
  intro eq
  have hb := (h.byte hi).1
  rw [eq] at hb
  exact absurd hb (by decide)

theorem safe (h : High a p len) : Apart BootPT.area p len := by
  obtain ⟨lo, bound, _⟩ := h
  exact ⟨by omega, fun q hq => .inl (Nat.lt_of_lt_of_le hq.2 (by omega))⟩

noncomputable def physical (l : Address_Translation) (p : Addr) : Address_Translation :=
  if 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes then
    splitTranslation l (Walk.wb (firstPageAccess l) p)
      (Walk.wb (secondPageAccess l) (p + BitVec.ofInt 64 (pageHeadBytes l.linear_address)))
  else singleTranslation l (Walk.wb l p)

theorem physical_bytes (l : Address_Translation) (p : Addr) (i : Nat) :
    physicalByteAddress (physical l p) i = p + BitVec.ofNat 64 i := by
  unfold physical
  split
  · simp only [physicalByteAddress, splitTranslation, Walk.wb, Walk.translated,
      firstPageAccess, Bool.true_and, pageHeadBytes_eq, BitVec.ofInt_natCast, Int.toNat_natCast]
    split
    · rename_i hi
      let k := 4096 - l.linear_address.toNat % 4096
      have hk : k ≤ i := by simpa [k] using hi
      change p + BitVec.ofNat 64 k + BitVec.ofNat 64 (i - k) = _
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_cancel' hk]
    · rfl
  · rfl

theorem layout (l : Address_Translation) (p : Addr) (len : Nat)
    (hn : l.num_bytes = len) (hcpl : 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3) :
    IdentityAccess (physical l p) p len := by
  refine ⟨?_, ?_, physical_bytes l p, ?_⟩
  · unfold physical
    split <;> exact hcpl
  · unfold physical
    split
    · intro _
      change 0 < pageHeadBytes l.linear_address ∧ pageHeadBytes l.linear_address < (len : Int)
      rw [pageHeadBytes_eq]
      omega
    · intro h
      contradiction
  · unfold physical
    split <;> rfl

theorem load (h : High a p (n / 8)) (m : Uart.Bus) :
    memLoad m p n = memLoad m.ram p n :=
  load_ram_of_off m p n h.off_status

theorem load_frame {P : Addr → Prop} (h : High a p (n / 8))
    (m b : Uart.Bus) (hf : Frame P m.ram b.ram)
    (inside : ∀ i, i < n / 8 → P (p + BitVec.ofNat 64 i)) :
    memLoad b p n = memLoad m p n := by
  rw [h.load b, h.load m]
  exact memLoad_congr fun i hi => congrArg (fun x : Option UInt8 => x.getD 0) (hf _ (inside i hi))

theorem exact_log (h : High a p (n / 8)) (m : Uart.Bus) (v : BitVec n) :
    (memStore m p v).storesRev = (entries p v).reverse ++ m.storesRev ∧
    (memStore m p v).writesRev = m.writesRev :=
  ⟨stores m p v, writes m p v h.off_uart⟩

variable [inst : Bindings] {s : BusCpu} {l : Address_Translation}

theorem translate (h : High l.linear_address p len) (hm : Walk.Machine inst s)
    (hr : s.CR3 = 0x1a00000) (ht : BootPT.Ready s.external.ram)
    (hs : Walk.Supervisor l) (kind : Memory_Access_Type)
    (hn : l.num_bytes = len) (hp : 0 < len) :
    (Translate_Linear_To_Physical.interpreted l kind).run s = (.ok (physical l p),s) := by
  have pos : 0 < l.num_bytes := by omega
  have hi : p.toNat < 2^38 := by have := h.hi; omega
  unfold physical
  split
  · rename_i cross
    let k := 4096 - l.linear_address.toNat % 4096
    have hk : k < len := by unfold k; omega
    have subrange := h.sub k 1 hk
    have first : Walk.Supervisor (firstPageAccess l) := ⟨hs.priv, hs.shadow⟩
    have second : Walk.Supervisor (secondPageAccess l) := ⟨hs.priv, hs.shadow⟩
    have left := Walk.high hm hr ht first kind h.lo hi h.offset
    have eq : (secondPageAccess l).linear_address = BitVec.add l.linear_address
        (BitVec.ofNat 64 k) := by
      simp only [secondPageAccess, pageHeadBytes_eq, BitVec.ofInt_natCast, k]
    have off : (secondPageAccess l).linear_address.toNat =
        0xffff800000000000 + (p + BitVec.ofNat 64 k).toNat := by
      rw [eq]
      exact subrange.offset
    have right := Walk.high hm hr ht second kind subrange.lo
      (by have := subrange.hi; omega) off
    rw [pageHeadBytes_eq, BitVec.ofInt_natCast]
    exact Walk.cross hm.cr0 pos cross left right
  · exact Walk.single hm.cr0 pos (by omega) (Walk.high hm hr ht hs kind h.lo hi h.offset)

theorem read (h : High l.linear_address p (n / 8)) (hm : Walk.Machine inst s)
    (hr : s.CR3 = 0x1a00000) (ht : BootPT.Ready s.external.ram)
    (hs : Walk.Supervisor l) (kind : Memory_Access_Type)
    (hcpl : 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3)
    (bytes : l.num_bytes = (n / 8 : Nat)) (hn : n % 8 = 0) (hp : 0 < n / 8)
    (present : ∀ i, i < n / 8 → (peek s.external.ram (p + BitVec.ofNat 64 i)).isSome) :
    (Translate_Linear_To_Physical.interpreted l kind >>= fun tr =>
      Physical_Mem_Read tr n).run s =
      (.ok (memLoad s.external.ram p n),
        {s with traceEventsRev := ("isa.memory", "load") :: s.traceEventsRev}) := by
  refine (specM_bind_run _ _ (h.translate hm hr ht hs kind bytes hp)).trans ?_
  have he := physicalMemRead_run n hn (layout l p _ bytes hcpl) s (hm.env.smrr s)
    (by intro i hi; rw [bus_present]; exact present i hi)
  rw [h.load] at he
  exact he

theorem write (h : High l.linear_address p (n / 8)) (hm : Walk.Machine inst s)
    (hr : s.CR3 = 0x1a00000) (ht : BootPT.Ready s.external.ram)
    (hs : Walk.Supervisor l) (v : BitVec n)
    (hcpl : 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3)
    (bytes : l.num_bytes = (n / 8 : Nat)) (hn : n % 8 = 0) (hp : 0 < n / 8)
    (present : ∀ i, i < n / 8 → (peek s.external.ram (p + BitVec.ofNat 64 i)).isSome) :
    (Translate_Linear_To_Physical.interpreted l .Memory_Write >>= fun tr =>
      Physical_Mem_Write tr n v).run s =
      (.ok (), { s with
        external := memStore s.external p v
        traceEventsRev := ("isa.memory", "store") :: s.traceEventsRev }) := by
  refine (specM_bind_run _ _ (h.translate hm hr ht hs .Memory_Write bytes hp)).trans ?_
  exact physicalMemWrite_run n hn (layout l p _ bytes hcpl) v s (hm.env.smrr s)
    (by intro i hi; rw [bus_present]; exact present i hi)

end High
end Kernel.Proofs.Direct.BusMemory
