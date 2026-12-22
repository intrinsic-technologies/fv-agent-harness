import Harness.Proofs.KernelSupport.LifterPaging
import Kernel.Spec.Statement
import X86Proofs.Program.ReadWrite.Store
import X86Proofs.Refine.Field
import X86Proofs.Lift.BareMachine

set_option autoImplicit false

namespace Harness.Proofs.KernelSupport.KernelRamModel

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging

private theorem and255 (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
private theorem and65535 (x : Nat) : x &&& 65535 = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16

private theorem byte_eq (v : BitVec 64) (i : Nat) (b : UInt8)
    (h : b.toNat = v.toNat / 2 ^ (8 * i) % 256) : b = UInt8.ofNat (v.toNat >>> (8 * i)) := by
  apply UInt8.toNat_inj.mp
  rw [h, Nat.shiftRight_eq_div_pow]
  exact (UInt8.toNat_ofNat' ..).symm

theorem ramWriteU64_eq_memStore (ram : Ram) (pa v : BitVec 64) :
    ramWriteU64 ram pa v = memStore ram pa v := by
  have hv := v.isLt
  have byte (i : Nat) (b : UInt8) (h : b.toNat = v.toNat / 2 ^ (8 * i) % 256) :
      b = UInt8.ofNat (v.toNat >>> (8 * i)) := byte_eq v i b h
  unfold ramWriteU64 ramWriteU32 ramWriteU16
  rw [memStore_eq_foldl]
  simp only [List.range, List.range.loop, List.foldl]
  rw [byte 0 ((UInt32.ofNat (BitVec.extractLsb' 0 32 v).toNat &&& 65535).toUInt16 &&& 255).toUInt8
      (by simp [Nat.shiftRight_eq_div_pow, and255] <;> omega),
    byte 1 ((UInt32.ofNat (BitVec.extractLsb' 0 32 v).toNat &&& 65535).toUInt16 >>> 8 &&& 255).toUInt8
      (by simp [Nat.shiftRight_eq_div_pow, and255, and65535] <;> omega),
    byte 2 ((UInt32.ofNat (BitVec.extractLsb' 0 32 v).toNat >>> 16 &&& 65535).toUInt16 &&& 255).toUInt8
      (by simp [Nat.shiftRight_eq_div_pow, and255] <;> omega),
    byte 3 ((UInt32.ofNat (BitVec.extractLsb' 0 32 v).toNat >>> 16 &&& 65535).toUInt16 >>> 8 &&& 255).toUInt8
      (by simp [Nat.shiftRight_eq_div_pow, and255, and65535] <;> omega),
    byte 4 ((UInt32.ofNat (BitVec.extractLsb' 32 32 v).toNat &&& 65535).toUInt16 &&& 255).toUInt8
      (by simp [Nat.shiftRight_eq_div_pow, and255] <;> omega),
    byte 5 ((UInt32.ofNat (BitVec.extractLsb' 32 32 v).toNat &&& 65535).toUInt16 >>> 8 &&& 255).toUInt8
      (by simp [Nat.shiftRight_eq_div_pow, and255, and65535] <;> omega),
    byte 6 ((UInt32.ofNat (BitVec.extractLsb' 32 32 v).toNat >>> 16 &&& 65535).toUInt16 &&& 255).toUInt8
      (by simp [Nat.shiftRight_eq_div_pow, and255] <;> omega),
    byte 7 ((UInt32.ofNat (BitVec.extractLsb' 32 32 v).toNat >>> 16 &&& 65535).toUInt16 >>> 8 &&& 255).toUInt8
      (by simp [Nat.shiftRight_eq_div_pow, and255, and65535] <;> omega)]
  rw [show pa + 2 + 1 = pa + 3#64 from by rw [BitVec.add_assoc]; rfl,
    show pa + 4 + 1 = pa + 5#64 from by rw [BitVec.add_assoc]; rfl,
    show pa + 4 + 2 = pa + 6#64 from by rw [BitVec.add_assoc]; rfl,
    show pa + 6#64 + 1 = pa + 7#64 from by rw [BitVec.add_assoc]; rfl]
  rw [show pa + 0#64 = pa from BitVec.add_zero pa]
  rfl

theorem entryAt_memStore (m : Ram) (a v : BitVec 64) : EntryAt (memStore m a v) a v := by
  refine ⟨fun i => memByte (memStore m a v) (a + BitVec.ofNat 64 i), fun i hi => ?_, ?_⟩
  · have h := memStore_getElem?_self m a v (by decide) i (by omega)
    simp [memByte, PhysicalMemory.read, h]
  · exact (memLoad_eq_assembleBytes (memStore m a v) a 64).symm.trans
      (memLoad_memStore m a (by decide) (by decide) v)

theorem EntryAt.of_agree {ram ram' : Ram} {addr val : BitVec 64} (h : EntryAt ram addr val)
    (agree : ∀ i < 8, ram'[addr + BitVec.ofNat 64 i]? = ram[addr + BitVec.ofNat 64 i]?) :
    EntryAt ram' addr val := by
  obtain ⟨bytes, read, bits⟩ := h
  exact ⟨bytes, fun i hi => (agree i hi).trans (read i hi), bits⟩

def fillWords (addr val : Nat → BitVec 64) (n : Nat) (ram : Ram) : Ram :=
  Nat.fold n (fun i _ acc => ramWriteU64 acc (addr i) (val i)) ram

theorem fillWords_succ (addr val : Nat → BitVec 64) (n : Nat) (ram : Ram) :
    fillWords addr val (n + 1) ram = memStore (fillWords addr val n ram) (addr n) (val n) := by
  rw [← ramWriteU64_eq_memStore]
  exact Nat.fold_succ n _ ram

theorem fillWords_other (addr val : Nat → BitVec 64) (n : Nat) (ram : Ram) (x : BitVec 64)
    (h : ∀ i < n, ∀ k < 8, addr i + BitVec.ofNat 64 k ≠ x) :
    (fillWords addr val n ram)[x]? = ram[x]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fillWords_succ, memStore_getElem?_of_ne _ _ _ _ (fun k hk => h n (by omega) k hk)]
    exact ih fun i hi => h i (by omega)

theorem fillWords_entry (addr val : Nat → BitVec 64) (n : Nat) (ram : Ram) (i : Nat) (hi : i < n)
    (apart : ∀ j < n, j ≠ i → ∀ k < 8, ∀ k' < 8,
      addr j + BitVec.ofNat 64 k ≠ addr i + BitVec.ofNat 64 k') :
    EntryAt (fillWords addr val n ram) (addr i) (val i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fillWords_succ]
    by_cases hin : i = n
    · subst hin
      exact entryAt_memStore _ _ _
    · refine EntryAt.of_agree (ih (by omega) fun j hj => apart j (by omega)) fun k' hk' => ?_
      exact memStore_getElem?_of_ne _ _ _ _ fun k hk => apart n (by omega) (Ne.symm hin) k hk k' hk'

theorem slot_toNat (parent va : BitVec 64) (shift : Nat) :
    (slot parent va shift).toNat =
      parent.toNat / 4096 % 2 ^ 40 * 4096 + va.toNat / 2 ^ shift % 512 * 8 := by
  show (BitVec.ofNat 64 ((0 : BitVec 12).toNat <<< 52 +
    (BitVec.ofNat 52 ((parent.extractLsb' 12 40).toNat <<< 12 +
      (BitVec.ofNat 12 ((va.extractLsb' shift 9).toNat <<< 3 +
        (0 : BitVec 3).toNat)).toNat)).toNat)).toNat = _
  have h1 := Nat.mod_lt (parent.toNat / 2 ^ 12) (show 0 < 2 ^ 40 by decide)
  have h2 := Nat.mod_lt (va.toNat / 2 ^ shift) (show 0 < 2 ^ 9 by decide)
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, show (0 : BitVec 12).toNat = 0 from rfl,
    show (0 : BitVec 3).toNat = 0 from rfl] at *
  omega

theorem physical_toNat (pte va : BitVec 64) :
    (physical pte va).toNat = pte.toNat / 4096 % 2 ^ 40 * 4096 + va.toNat % 4096 := by
  show (BitVec.ofNat 64 ((BitVec.ofNat 52 ((0 : BitVec 12).toNat <<< 40 +
    (pte.extractLsb' 12 40).toNat)).toNat <<< 12 + (va.extractLsb' 0 12).toNat)).toNat = _
  have h1 := Nat.mod_lt (pte.toNat / 2 ^ 12) (show 0 < 2 ^ 40 by decide)
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, show (0 : BitVec 12).toNat = 0 from rfl,
    Nat.pow_zero, Nat.div_one] at *
  omega

structure LowPath (T : BitVec 64 → Prop) (ram : Ram) (cr3 va : BitVec 64) (p : Path) : Prop where
  entries : p.InRam ram cr3 va
  valid : p.Ready
  resolves : physical p.pte va = va
  writable : ∀ l, (p.translation l).is_write_allowed = true
  supervisor : ∀ l, (p.translation l).is_user_mode_address = false
  pat : ∀ l, (p.translation l).page_pat_pcd_pwt = 0
  frozen : ∀ addr ∈ TableSlots p cr3 va, ∀ i < 8, T (addr + BitVec.ofNat 64 i)

def LowTables (T : BitVec 64 → Prop) (cr3 : BitVec 64) (lowLimit : Nat) (ram : Ram) : Prop :=
  ∀ va : BitVec 64, 4096 ≤ va.toNat → va.toNat < lowLimit → ∃ p, LowPath T ram cr3 va p

theorem LowPath.of_agree {T : BitVec 64 → Prop} {ram ram' : Ram} {cr3 va : BitVec 64} {p : Path}
    (h : LowPath T ram cr3 va p) (agree : ∀ x, T x → ram'[x]? = ram[x]?) :
    LowPath T ram' cr3 va p := by
  have keep {addr val} (hm : addr ∈ TableSlots p cr3 va) (e : EntryAt ram addr val) :
      EntryAt ram' addr val :=
    EntryAt.of_agree e fun i hi => agree _ (h.frozen addr hm i hi)
  exact { h with entries := ⟨keep (by simp [TableSlots]) h.entries.l4,
    keep (by simp [TableSlots]) h.entries.l3, keep (by simp [TableSlots]) h.entries.l2,
    keep (by simp [TableSlots]) h.entries.l1⟩ }

theorem LowTables.of_agree {T : BitVec 64 → Prop} {ram ram' : Ram} {cr3 : BitVec 64}
    {lowLimit : Nat} (h : LowTables T cr3 lowLimit ram) (agree : ∀ x, T x → ram'[x]? = ram[x]?) :
    LowTables T cr3 lowLimit ram' := fun va hlo hhi =>
  let ⟨p, hp⟩ := h va hlo hhi
  ⟨p, hp.of_agree agree⟩

theorem LowTables.mono {T T' : BitVec 64 → Prop} {ram : Ram} {cr3 : BitVec 64}
    {lowLimit lowLimit' : Nat} (h : LowTables T cr3 lowLimit ram) (hT : ∀ x, T x → T' x)
    (hle : lowLimit' ≤ lowLimit) : LowTables T' cr3 lowLimit' ram := fun va hlo hhi =>
  let ⟨p, hp⟩ := h va hlo (Nat.lt_of_lt_of_le hhi hle)
  ⟨p, { hp with frozen := fun addr hm i hi => hT _ (hp.frozen addr hm i hi) }⟩

section WidePaging
set_option backward.isDefEq.lazyWhnfCore true
open scoped X86.Runtime.Syntax

theorem wideBits_of_high {e : BitVec 64} (h : e.extractLsb' 32 20 = 0) {n : Nat} (ge : 32 ≤ n)
    (le : n ≤ 52) : e.extractLsb' n (52 - n) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have b := congrArg (·.getLsbD (n - 32 + i)) h
  simp only [BitVec.getLsbD_extractLsb'] at b ⊢
  have e1 : 32 + (n - 32 + i) = n + i := by omega
  simp only [show n - 32 + i < 20 by omega, decide_true, Bool.true_and, e1] at b
  simp [hi, b]

theorem highClear_of_frame {e : BitVec 64} (h : e.toNat / 4096 % 2 ^ 40 < 2 ^ 20) :
    e.extractLsb' 32 20 = 0 := by
  apply BitVec.eq_of_toNat_eq
  have he := e.isLt
  have z : (0 : BitVec 20).toNat = 0 := rfl
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, z] at ⊢
  simp only [Nat.reducePow] at h he ⊢
  omega

theorem highClear_of_slot {e va : BitVec 64} {shift : Nat}
    (h : (slot e va shift).toNat < 2 ^ 32) : e.extractLsb' 32 20 = 0 := by
  apply highClear_of_frame
  rw [slot_toNat] at h
  omega

theorem highClear_of_resolves {pte va : BitVec 64} (h : physical pte va = va)
    (hva : va.toNat < 2 ^ 32) : pte.extractLsb' 32 20 = 0 := by
  apply highClear_of_frame
  have e := congrArg BitVec.toNat h
  rw [physical_toNat] at e
  omega

structure HighClear (p : Path) : Prop where
  l4 : p.pml4e.extractLsb' 32 20 = 0
  l3 : p.pdpte.extractLsb' 32 20 = 0
  l2 : p.pde.extractLsb' 32 20 = 0
  l1 : p.pte.extractLsb' 32 20 = 0

theorem highClear_of_walk {T : BitVec 64 → Prop} {p : Path} {cr3 va : BitVec 64}
    (low : ∀ x, T x → x.toNat < 2 ^ 32)
    (frozen : ∀ addr ∈ TableSlots p cr3 va, ∀ i < 8, T (addr + BitVec.ofNat 64 i))
    (resolves : physical p.pte va = va) (hva : va.toNat < 2 ^ 32) : HighClear p := by
  have at0 (addr : BitVec 64) (hm : addr ∈ TableSlots p cr3 va) : addr.toNat < 2 ^ 32 := by
    have := low _ (frozen addr hm 0 (by decide))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact ⟨highClear_of_slot (at0 (slot p.pml4e va 30) (by simp [TableSlots])),
    highClear_of_slot (at0 (slot p.pdpte va 21) (by simp [TableSlots])),
    highClear_of_slot (at0 (slot p.pde va 12) (by simp [TableSlots])),
    highClear_of_resolves resolves hva⟩

theorem wideReserved_run (s : RamState) (n : Nat) (le : n ≤ 52) (e : BitVec 64)
    (low : e.extractLsb' n (52 - n) = 0)
    (hc : ((51 : Int) - (n : Int) + 1).toNat = ((52 : Int) + -(n : Int)).toNat) :
    (do
      let w ← (do
        Runtime.assert (decide ((n : Int) ≤ 52))
        let x ← Runtime.requireSliceInclusive e 51 (n : Int)
        pure (BitVec.cast hc x : Runtime.Bits (52 + -(n : Int))))
      liftM (Std.Bits.Is_Zero w) : Runtime.SpecM X86.Exception RamState Bool).run s = (.ok true, s) := by
  have a1 : decide ((n : Int) ≤ 52) = true := by simp; omega
  have v : Runtime.BitSlice.validInclusive e 51 (n : Int) = true := by
    simp [Runtime.BitSlice.validInclusive, Runtime.BitSlice.size]; omega
  have z : (BitVec.cast hc (BitVec.extractLsb' n ((51 : Int) - (n : Int) + 1).toNat e) :
      Runtime.Bits (52 + -(n : Int))) = 0 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((51 : Int) - (n : Int) + 1).toNat = 52 - n := by omega
    rw [BitVec.toNat_cast]
    have := congrArg BitVec.toNat low
    simp only [BitVec.extractLsb'_toNat] at this ⊢
    rw [h1]; simpa using this
  have pos : (0 : Int) ≤ 52 + -(n : Int) := by omega
  simp [Runtime.requireSliceInclusive, a1, v, Runtime.assert, z, Std.Bits.Is_Zero, Std.Bits.Zero,
    liftM, monadLift, MonadLift.monadLift, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, pure, ExceptT.pure, StateT.pure, Except.pure, pos, Runtime.zeroBits,
    Except.bind, Except.mapError]

private theorem wideEntry_read [b : Bindings] {s : RamState} (smrr : Prelude.SMRRUnblocked b s)
    {pa value : BitVec 64} (h : EntryAt s.external pa value)
    (va : BitVec 64) (pat : BitVec 3) (level : Paging_Level_Type) :
    (Physical_Mem_Read_PTW va pa 64 pat level).run s = (.ok value, s) := by
  obtain ⟨bytes, hm, rfl⟩ := h
  exact physicalMemReadPTW64_run s smrr va pa pat level bytes hm

private theorem wideKeys_disabled {s : RamState} (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (pks : s.CR4.PKS = 0) (l : Address_Translation) (access : Memory_Access_Type)
    (key : BitVec 4) (user : Bool) :
    (Check_Protection_Key_Access_Violation l access key user).run s = (.ok (), s) := by
  cases user
  · unfold Check_Protection_Key_Access_Violation
    split
    · rfl
    · have hpks : X86.CR4.PKS.run s = (.ok 0, s) := by
        change (Except.ok s.CR4.PKS, s) = _
        rw [pks]
      spec_bind_with hpks
      repeat spec_bind_rfl!
      rfl
  · exact checkProtectionKeyAccessViolation_run s cr4 l access key

private theorem widePreset_leaf_run [Bindings] (s : RamState) (va pa : BitVec 64) (pat : BitVec 3)
    (v : BitVec 64) (a : Level_5_Or_4_Paging_PTE_Type.A v = 1)
    (d : Level_5_Or_4_Paging_PTE_Type.D v = 1) (update : Bool) :
    (Page_AD_Bit_Update va pa pat v[0 +: 8] .PTE update).run s = (.ok (), s) := by
  have ha : AD_Assist_Byte.A v[0 +: 8] = 1 := by
    change v.extractLsb' 5 1 = 1 at a
    change (v.extractLsb' 0 8).extractLsb' 5 1 = 1
    rw [BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    assumption
  have hd : AD_Assist_Byte.D v[0 +: 8] = 1 := by
    change v.extractLsb' 6 1 = 1 at d
    change (v.extractLsb' 0 8).extractLsb' 6 1 = 1
    rw [BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    assumption
  unfold Page_AD_Bit_Update
  simp only [ha, hd, BEq.rfl, HAnd.hAnd, AndOp.and, HOr.hOr, OrOp.or, strictAnd, strictOr, Bool.true_or, Bool.and_self, ite_true]
  rfl

private theorem wideWrite_permission (s : RamState) (tr : Translation) (l : Address_Translation)
    (access : Memory_Access_Type) (c : Prop) [Decidable c] (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (shadow : l.is_shadow_stack_access = false)
    (write : access = .Memory_Write ∨ access = .Memory_Read_Modify_Write) :
    ∃ b, (if c then Check_User_Mode_Access_Permission tr l access
          else Check_Supervisor_Mode_Access_Permission tr l access).run s = (.ok b,s) := by
  rcases write with rfl | rfl <;> split <;>
    cases hu : tr.is_user_mode_address <;> cases hw : tr.is_write_allowed <;>
    by_cases wp : s.CR0.extractLsb' 16 1 = 0#1 <;>
    simp [Check_User_Mode_Access_Permission, Check_Supervisor_Mode_Access_Permission, X86.CR4.SMAP,
      X86.CR0.WP, get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
      ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
      StateT.pure, ExceptT.lift, Functor.map, Bind.bind, StateT.map, StateT.get, Pure.pure,
      x86_runtime, supportedIntegerCR4_extractLsb_smap cr4, shadow, hu, hw, wp] <;>
    first | exact Or.inl rfl | exact Or.inr rfl | (split <;> first | exact Or.inl rfl | exact Or.inr rfl)

theorem wideWalk [b : Bindings] (s : RamState) (l : Address_Translation) (access : Memory_Access_Type)
    (p : Path) (mem : p.InRam s.external s.CR3 l.linear_address) (v : p.Ready)
    (smrr : Prelude.SMRRUnblocked b s) (cr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (pks : s.CR4.PKS = 0) (n : Nat) (maxPA : b.processor.config.Max_Physical_Address = (n : Int))
    (ge : 32 ≤ n) (le : n ≤ 52)
    (low4 : p.pml4e.extractLsb' n (52 - n) = 0) (low3 : p.pdpte.extractLsb' n (52 - n) = 0)
    (low2 : p.pde.extractLsb' n (52 - n) = 0) (low1 : p.pte.extractLsb' n (52 - n) = 0)
    (cet : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_CET_SS_Encoding b)
    (shadow : l.is_shadow_stack_access = false) :
    (Translate_With_4Level_Paging l access).run s = (.ok (p.translation l),s) := by
  obtain ⟨cet, hCET⟩ := cet
  have guard : (Runtime.guardedBool true (fun () => HLAT.Is_Address_Enabled l.linear_address)).run s =
      (.ok ⟨false, fun _ => rfl⟩, s) := by
    unfold Runtime.guardedBool
    simp only [dite_true]
    rw [specM_bind_run _ _ (hlatIsAddressEnabled_run s l.linear_address)]
    rfl
  have mx : (liftM (Config.Read.Max_Physical_Address (exception := X86.Exception)) :
      Runtime.SpecM X86.Exception RamState Int).run s = (.ok (n : Int),s) := by
    show (Config.Read.Max_Physical_Address,s) = _
    unfold Config.Read.Max_Physical_Address
    rw [show (Config.Value.Max_Physical_Address.value : Int) = (n : Int) from maxPA]
    have r : Runtime.inRange (n : Int) 32 52 = true := by
      simp only [Runtime.inRange, Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [Config.Check.Max_Physical_Address, Runtime.assert, r]
    rfl
  rw [Translate_With_4Level_Paging]
  spec_bind_with guard
  spec_bind_with (show (get : Runtime.SpecM X86.Exception RamState RamState).run s = (.ok s,s) from rfl)
  spec_bind_with (show (pure (Runtime.sliceInclusive s.CR3 51 12) :
    Runtime.SpecM X86.Exception RamState (BitVec 40)).run s = (.ok _,s) from rfl)
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception RamState _).run s = (.ok 0,s) from rfl)
  spec_bind_with (show (Std.Bits.Zero 3 : Runtime.SpecM X86.Exception RamState _).run s = (.ok 0,s) from rfl)
  spec_bind_with (show (X86.CR3.PCD : Runtime.SpecM X86.Exception RamState _).run s =
    (.ok (s.CR3.extractLsb' 4 1),s) from rfl)
  spec_bind_with (show (X86.CR3.PWT : Runtime.SpecM X86.Exception RamState _).run s =
    (.ok (s.CR3.extractLsb' 3 1),s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (wideEntry_read smrr mem.l4 _ _ _)
  simp only [v.present4, v.small4, v.accessed4, v.executable4, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, HOr.hOr, OrOp.or, HAnd.hAnd, AndOp.and, strictAnd, strictOr, Bool.and_false,
    Bool.false_and, Bool.false_or, Bool.or_false]
  spec_bind_rfl!
  spec_bind_rfl!
  spec_bind_with mx
  refine (specM_bind_run _ _ (value := true) (t := s) ?_).trans ?_
  · rw [specM_bind_run _ _ mx]
    exact wideReserved_run s n le _ low4 _
  simp only [Bool.not_true, Bool.and_false, Bool.or_false]
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception RamState _).run s = (.ok 0,s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (wideEntry_read smrr mem.l3 _ _ _)
  simp only [v.present3, v.small3, v.accessed3, v.executable3, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, Bool.and_false, Bool.false_or]
  spec_bind_rfl!
  spec_bind_with mx
  refine (specM_bind_run _ _ (value := true) (t := s) ?_).trans ?_
  · rw [specM_bind_run _ _ mx]
    exact wideReserved_run s n le _ low3 _
  simp only [Bool.not_true, Bool.and_false]
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception RamState _).run s = (.ok 0,s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (wideEntry_read smrr mem.l2 _ _ _)
  simp only [v.present2, v.small2, v.accessed2, v.executable2, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, Bool.and_false, Bool.false_or]
  spec_bind_rfl!
  spec_bind_with mx
  refine (specM_bind_run _ _ (value := true) (t := s) ?_).trans ?_
  · rw [specM_bind_run _ _ mx]
    exact wideReserved_run s n le _ low2 _
  simp only [Bool.not_true, Bool.and_false]
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception RamState _).run s = (.ok 0,s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (wideEntry_read smrr mem.l1 _ _ _)
  simp only [v.present1, v.accessed1, v.executable1, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte, Bool.and_false, Bool.false_and, Bool.false_or]
  spec_bind_rfl!
  spec_bind_with mx
  refine (specM_bind_run _ _ (value := true) (t := s) ?_).trans ?_
  · rw [specM_bind_run _ _ mx]
    exact wideReserved_run s n le _ low1 _
  simp only [Bool.not_true, Bool.and_false]
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (show (Std.Bits.Zero 12 : Runtime.SpecM X86.Exception RamState _).run s = (.ok 0,s) from rfl)
  refine (specM_bind_run _ _ (t := s) rfl).trans ?_
  spec_bind_with (wideKeys_disabled cr4 pks l access _ _)
  cases access <;>
    repeat first
      | spec_bind_with (cpuidCETSS_run hCET)
      | spec_bind_with (widePreset_leaf_run s _ _ _ _ v.accessed1 v.dirty _)
      | spec_bind_rfl!
  all_goals first | rfl | (
    first
      | obtain ⟨_, hp⟩ := wideWrite_permission s (p.translation l) l .Memory_Write
          ((l.translation_cpl == 3 && !l.is_implicit_supervisor_mode_access) = true) cr4 shadow (Or.inl rfl)
        spec_bind_with hp
      | obtain ⟨_, hp⟩ := wideWrite_permission s (p.translation l) l .Memory_Read_Modify_Write
          ((l.translation_cpl == 3 && !l.is_implicit_supervisor_mode_access) = true) cr4 shadow (Or.inr rfl)
        spec_bind_with hp
    spec_bind_with (widePreset_leaf_run s _ _ _ _ v.accessed1 v.dirty _)
    rfl)

theorem wideSetLAMCanonical_id [X86.Machine.Bindings] (s : RamState) (x : BitVec 64)
    (hsup : s.CR4.extractLsb' 28 1 = 0) (h57 : s.CR3.extractLsb' 61 1 = 0)
    (h48 : s.CR3.extractLsb' 62 1 = 0) :
    (Set_LAM_Canonical x : X86.Runtime.SpecM X86.Exception RamState (BitVec 64)) s = (.ok x, s) := by
  unfold Set_LAM_Canonical
  by_cases h63 : x.extractLsb' 63 1 = 1#1 <;>
  simp [X86.CR4.LAM_SUP, X86.CR3.LAM_U57, X86.CR3.LAM_U48, x86_runtime, bind, pure, get,
    getThe, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind, Pure.pure,
    ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, hsup, h57, h48, h63]

theorem wideCanonicalData [Bindings] (s : RamState) (address : BitVec 64) (count : Nat)
    (hpg : s.CR0.extractLsb' 31 1 = 1) (hpae : s.CR4.extractLsb' 5 1 = 1)
    (hla57 : s.CR4.extractLsb' 12 1 = 0) (hlme : s.IA32_EFER.LME = 1)
    (lam : ∃ bit, Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding bit)
    (hset : ∀ x, (Set_LAM_Canonical x : X86.Runtime.SpecM X86.Exception RamState (BitVec 64)) s =
      (.ok x, s))
    (hpos : 0 < count)
    (hfirst : Is_Canonical_Wrt_Position address 48 = .ok true)
    (hlast : Is_Canonical_Wrt_Position (address + BitVec.ofNat 64 count - 1#64) 48 = .ok true)
    (ignoreLAM : Bool) :
    (Is_Canonical_Wrt_Paging_Mode address ((count : Int) * 8) ignoreLAM).run s = (.ok true, s) := by
  obtain ⟨bit,hr⟩ := lam
  have hl : CPUID_LAM s = (.ok bit,s) := by unfold CPUID_LAM; exact readCPUIDFeature_run hr
  have hnonneg : 0 ≤ ((count : Int) * 8) := by omega
  have hnonzero : ((count : Int) * 8) ≠ 0 := by omega
  cases bit <;> cases ignoreLAM <;>
  simp [Is_Canonical_Wrt_Paging_Mode, hl, hset, cr0PG_eq, cr4PAE_eq, X86.CR4.LA57, bind, pure, get,
    getThe, ExceptT.bind, ExceptT.pure, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind, Pure.pure,
    ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, x86_runtime,
    hpg, hpae, hla57, hlme, stdSubtractInt_eq_ok (n := 64) _ _ (by decide),
    hfirst, Except.mapError, strictAnd, HAnd.hAnd, AndOp.and, Bool.and, hnonneg, hnonzero] <;>
  rw [hlast] <;> rfl

theorem wideCanonicalLow [Bindings] (s : RamState) (address : BitVec 64) (count : Nat)
    (hcr0 : Prelude.SupportedIntegerCR0 s.CR0) (hcr4 : Prelude.SupportedIntegerCR4 s.CR4)
    (hlme : s.IA32_EFER.LME = 1)
    (lam : ∃ bit, Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding bit)
    (hset : ∀ x, (Set_LAM_Canonical x : X86.Runtime.SpecM X86.Exception RamState (BitVec 64)) s =
      (.ok x, s))
    (haddr : address.toNat < 2^32) (hbound : address.toNat + count ≤ 2^32)
    (ignoreLAM : Bool := false) :
    (Is_Canonical_Wrt_Paging_Mode address ((count : Int) * 8) ignoreLAM).run s = (.ok true, s) := by
  have hfirst := isCanonicalWrtPosition48_run_of_low32 address haddr
  have hpg := supportedIntegerCR0_extractLsb_pg hcr0
  have hpae := supportedIntegerCR4_extractLsb_pae hcr4
  have hla57 := supportedIntegerCR4_extractLsb_la57 hcr4
  rcases Nat.eq_zero_or_pos count with rfl | hpos
  · obtain ⟨bit,hr⟩ := lam
    have hl : CPUID_LAM s = (.ok bit,s) := by unfold CPUID_LAM; exact readCPUIDFeature_run hr
    cases bit
    · exact isCanonicalWrtPagingMode_run_zero s address hpg hpae hla57 hlme hl hfirst ignoreLAM
    · cases ignoreLAM <;>
      simp [Is_Canonical_Wrt_Paging_Mode, hl, hset, cr0PG_eq, cr4PAE_eq, X86.CR4.LA57, bind, pure,
        get, getThe, ExceptT.bind, ExceptT.pure, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
        StateT.bind, StateT.pure, MonadStateOf.get, StateT.get, Functor.map, StateT.map, Bind.bind,
        Pure.pure, ExceptT.lift, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
        x86_runtime, hpg, hpae, hla57, hlme, hfirst, Except.mapError, strictAnd, HAnd.hAnd,
        AndOp.and, Bool.and]
  have hlast : Is_Canonical_Wrt_Position
      (address + BitVec.ofNat 64 count - 1#64) 48 = .ok true := by
    apply isCanonicalWrtPosition48_run_of_low32
    have ha : (address + BitVec.ofNat 64 count).toNat = address.toNat + count := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := count) (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  exact wideCanonicalData s address count hpg hpae hla57 hlme lam hset hpos hfirst hlast ignoreLAM

theorem wideWidth [b : Bindings] (h : 32 ≤ b.processor.config.Max_Physical_Address ∧
    b.processor.config.Max_Physical_Address ≤ 52) :
    ∃ n : Nat, b.processor.config.Max_Physical_Address = (n : Int) ∧ 32 ≤ n ∧ n ≤ 52 :=
  ⟨b.processor.config.Max_Physical_Address.toNat, by omega, by omega, by omega⟩

end WidePaging

open X86.Machine.Bindings.PhysicalAccess

abbrev TableBytes (L : LayoutConfig) : BitVec 64 → Prop := fun a => L.pageTables.contains a

structure KernelLowReady [b : Bindings] (L : LayoutConfig) (cr3 : BitVec 64) (lowLimit : Nat)
    (s : RamState) : Prop where
  cpu : CpuReady s
  running : Prelude.ExecutionReady s
  decoder : DecoderFeatures s
  kernel : s.CPL = 0
  rpl : X86.Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) = 0
  csCode : s.CS.is_code.isSome
  csData : s.CS.is_64bit_mode_data_segment.isSome
  stack : s.SS.is_stack = some true
  ssCode : s.SS.is_code.isSome
  ssData : s.SS.is_64bit_mode_data_segment.isSome
  dsCode : s.DS.is_code.isSome
  dsData : s.DS.is_64bit_mode_data_segment.isSome
  root : s.CR3 = cr3
  kernelRoot : cr3 = L.kernelPml4 ∨ ∃ i, cr3 = L.slotPml4 i
  aligned : cr3.toNat % 4096 = 0
  rootBound : cr3.toNat < 2 ^ 48
  cr0 : Prelude.SupportedIntegerCR0 s.CR0
  cr4 : Prelude.SupportedIntegerCR4 s.CR4
  pks : s.CR4.PKS = 0
  maxPA : 32 ≤ b.processor.config.Max_Physical_Address ∧
    b.processor.config.Max_Physical_Address ≤ 52
  poolLow : L.pageTables.base.toNat + L.pageTables.size ≤ 2 ^ 32
  smrr : Prelude.SMRRUnblocked b s
  memoryType : Prelude.WriteBackMemoryType b s 0
  lam : ∃ bit, Prelude.ReportsCPUFeature b.processor s CPUID_LAM_Encoding bit
  lass : ∃ bit, Prelude.ReportsCPUFeature b.processor s CPUID_LASS_Encoding bit
  lamSup : s.CR4.extractLsb' 28 1 = 0
  lassOff : s.CR4.extractLsb' 27 1 = 0
  limit : lowLimit ≤ 2 ^ 32
  tables : LowTables (TableBytes L) cr3 lowLimit s.external

section Ready

variable [b : Bindings] {L : LayoutConfig} {cr3 : BitVec 64} {lowLimit : Nat} {s t : RamState}

theorem KernelLowReady.cr3Lam (h : KernelLowReady L cr3 lowLimit s) :
    s.CR3.extractLsb' 61 1 = 0 ∧ s.CR3.extractLsb' 62 1 = 0 := by
  rw [h.root]
  have hb := h.rootBound
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;>
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by decide)))] <;>
    rfl

theorem KernelLowReady.setLAMCanonical (h : KernelLowReady L cr3 lowLimit s) (x : BitVec 64) :
    (Set_LAM_Canonical x : X86.Runtime.SpecM X86.Exception RamState (BitVec 64)) s = (.ok x, s) :=
  wideSetLAMCanonical_id s x h.lamSup h.cr3Lam.1 h.cr3Lam.2

theorem KernelLowReady.canonical (h : KernelLowReady L cr3 lowLimit s) (address : BitVec 64)
    (count : Nat) (haddr : address.toNat < 2 ^ 32) (hbound : address.toNat + count ≤ 2 ^ 32)
    (ignoreLAM : Bool := false) :
    (Is_Canonical_Wrt_Paging_Mode address ((count : Int) * 8) ignoreLAM).run s = (.ok true, s) :=
  wideCanonicalLow s address count h.cr0 h.cr4 h.cpu.efer.lme h.lam h.setLAMCanonical haddr hbound
    ignoreLAM

end Ready

def LowDomain (lowLimit : Nat) (ram : Ram) : Prop :=
  ∀ x : BitVec 64, x.toNat < 2 ^ 32 → (ram[x]?).isSome → 4096 ≤ x.toNat ∧ x.toNat < lowLimit

theorem LowDomain.range {lowLimit : Nat} {ram : Ram} (h : LowDomain lowLimit ram)
    (lin : BitVec 64) (count : Nat) (hpos : 0 < count) (hlow : lin.toNat + count ≤ 2 ^ 32)
    (present : ∀ i, i < count → (ram[lin + BitVec.ofNat 64 i]?).isSome) :
    4096 ≤ lin.toNat ∧ lin.toNat + count ≤ lowLimit := by
  have e (i : Nat) (hi : i < count) : (lin + BitVec.ofNat 64 i).toNat = lin.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h0 := h _ (by rw [e 0 hpos]; omega) (present 0 hpos)
  have h1 := h _ (by rw [e (count - 1) (by omega)]; omega) (present (count - 1) (by omega))
  rw [e 0 hpos] at h0
  rw [e (count - 1) (by omega)] at h1
  omega

theorem LowDomain.memStore {lowLimit : Nat} {ram : Ram} (h : LowDomain lowLimit ram)
    (lin : BitVec 64) {n : Nat} (v : BitVec n)
    (inside : ∀ i, i < n / 8 → 4096 ≤ (lin + BitVec.ofNat 64 i).toNat ∧
      (lin + BitVec.ofNat 64 i).toNat < lowLimit) :
    LowDomain lowLimit (memStore ram lin v) := by
  intro x hx hs
  by_cases hc : ∃ i, i < n / 8 ∧ lin + BitVec.ofNat 64 i = x
  · obtain ⟨i, hi, rfl⟩ := hc
    exact inside i hi
  · rw [memStore_getElem?_of_ne _ _ _ _ fun i hi he => hc ⟨i, hi, he⟩] at hs
    exact h x hx hs

section Machine

open X86Proofs.Lift X86Proofs.CFG

variable [b : Bindings] (L : LayoutConfig) (cr3 : BitVec 64) (lowLimit : Nat)

variable {L cr3 lowLimit} {code blockCode : CodeMap}

noncomputable def frozenTables (L : LayoutConfig) (ram : Ram) : CodeMap :=
  (List.range L.pageTables.size).filterMap fun i =>
    (ram[L.pageTables.base + BitVec.ofNat 64 i]?).map fun byte =>
      (L.pageTables.base + BitVec.ofNat 64 i, byte)

end Machine

namespace Demo

open Harness.Proofs.KernelSupport.LiftedEth.Fn.eth_filter_check (code live)
open X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open Harness.Proofs.KernelSupport.LifterPaging.EthBlock (movBytes nopBytes instrs)

namespace Example

open Harness.Proofs.KernelSupport.LiftedEth.Fn
open Harness.Proofs.KernelSupport.LifterPaging.Example (blockBytes)

def query : Cpuid.Query := fun _ _ leaf _ => .ok <| match leaf with
  | 0 => (7,0,0,0)
  | 1 => (0,0,0,0x7019000)
  | 0x80000000 => (0x80000008,0,0,0)
  | 0x80000008 => (0x3034,0,0,0)
  | _ => (0,0,0,0)

@[instance_reducible] def processor : Processor :=
  ((Processor.initialize query Harness.Proofs.KernelSupport.PagingFixture.seed .Core 64).toOption.get
    (by decide +kernel))

@[instance_reducible] def platform : Bindings :=
  { Harness.Proofs.KernelSupport.PagingFixture.platform with processor := processor }

local instance : Bindings := platform

def startVA : BitVec 64 := 0x20653e
def blockCode : CodeMap := codeRange startVA blockBytes

def imageRam (xs : CodeMap) : Ram :=
  xs.foldr (fun x m => m.insert x.1 x.2) Ram.empty

def ram : Ram := installBootPageTables c6iMetalLayout (imageRam blockCode)

noncomputable def program : CodeMap := blockCode ++ frozenTables c6iMetalLayout ram

end Example

end Demo

end Harness.Proofs.KernelSupport.KernelRamModel
