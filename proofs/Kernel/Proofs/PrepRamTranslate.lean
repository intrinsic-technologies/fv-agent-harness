import Kernel.Proofs.PrepRamWalk
import Kernel.Proofs.PrepRamFixed
import Kernel.Proofs.Canonical

namespace Kernel.Proofs.Direct.PrepRam
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
open Walk (Width Supervisor translated Path wb PlatformControls)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

structure Machine (inst : Bindings) (s : RamState) : Prop extends Cache.Firmware s where
  env : PlatformControls inst
  cr4 : s.CR4 = 0x620#64
  nxe : s.IA32_EFER.NXE = 1
  lme : s.IA32_EFER.LME = 1
  lma : s.IA32_EFER.LMA = 1
  cr3 : s.CR3.toNat < 2^38

variable [inst : Bindings] {s : RamState} {l : Address_Translation} {p : Addr}

theorem Machine.control (h : Machine inst s) : Controls inst s := by
  refine ⟨?_,h.env.smrr s,h.env.features s _,h.cr0,h.cr4,h.nxe,h.lme⟩
  obtain ⟨e,he,hp,_⟩ := h.env
  unfold Width
  rw [hp]
  exact ⟨he.1.2.1,he.1.2.2.1⟩

theorem Machine.transfer {t : RamState} (h : Machine inst s) (eq : fixedPart t = fixedPart s) :
    Machine inst t := by
  have c := SameControls.of_fixedPart eq
  have ef : t.IA32_EFER = s.IA32_EFER := congrArg (·.IA32_EFER) eq
  have root : t.CR3 = s.CR3 := congrArg (·.CR3) eq
  refine ⟨?_,h.env,c.cr4.trans h.cr4,ef ▸ h.nxe,ef ▸ h.lme,ef ▸ h.lma,root ▸ h.cr3⟩
  exact ⟨c.cr0.trans h.cr0,c.pat.trans h.pat,c.mtrrDefType.trans h.deft,
    c.mtrrFixed.trans h.fixed,c.mtrrBase.trans h.base,c.mtrrMask.trans h.mask⟩

theorem translate (h : Machine inst s) (hs : Supervisor l) (access : Memory_Access_Type)
    (path : Path s.external s.CR3 l.linear_address p) (hp : p.toNat < 0xa0000 ∨ Cache.RamAddress p) :
    (Translate l access).run s = (.ok (wb l p),s) := by
  have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 5 1),s) = _
    rw [h.cr4]; rfl
  have la : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [h.cr4]; rfl
  have hm : (Get_Memory_Type p (Cache.selector .Memory_Type_Write_Back)).run s =
      (.ok .Memory_Type_Write_Back,s) := by
    rcases hp with fixed | ram
    · exact fixedGet (inst := inst) (p := p) s h.toFirmware h.env fixed
    · exact Cache.get (inst := inst) (p := p) (t := .Memory_Type_Write_Back) s h.toFirmware h.env (.ram ram)
  unfold Translate
  spec_bind_with pae
  spec_bind_with (show (get : Action RamState).run s = (.ok s,s) from rfl)
  rw [h.lme]
  spec_bind_with la
  spec_bind_with (read_four h.control hs access path)
  rw [hs.shadow]
  spec_bind_with (rights h.cr0 h.nxe hs access p)
  spec_bind_with (no_ept s)
  spec_bind_with (specM_liftNoSourceException_run _ _ _ _ hm)
  rfl

theorem identity (h : Machine inst s) (hr : s.CR3 = 0x1a00000)
    (ht : BootPT.Ready s.external) (hs : Supervisor l) (access : Memory_Access_Type)
    (lo : 4096 ≤ l.linear_address.toNat)
    (wbRange : l.linear_address.toNat < 0xa0000 ∨ 0x100000 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat < 2^30) :
    (Translate l access).run s = (.ok (wb l l.linear_address),s) := by
  apply translate h hs
  · rw [hr]
    exact ht.identity (by omega) hi
  · unfold Cache.RamAddress Cache.device
    omega

theorem high (h : Machine inst s) (hr : s.CR3 = 0x1a00000)
    (ht : BootPT.Ready s.external) (hs : Supervisor l) (access : Memory_Access_Type)
    (lo : 2^32 ≤ p.toNat) (hi : p.toNat < 2^38)
    (off : l.linear_address.toNat = 0xffff800000000000 + p.toNat) :
    (Translate l access).run s = (.ok (wb l p),s) := by
  apply translate h hs
  · rw [hr]
    exact ht.direct lo hi off
  · right
    unfold Cache.RamAddress Cache.device
    omega

theorem Machine.lass (h : Machine inst s) (l : Address_Translation) :
    (Check_LASS_Violation l).run s = (.ok (),s) := by
  have off : X86.CR4.LASS.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 27 1),s) = _
    rw [h.cr4]; rfl
  obtain ⟨b,hb⟩ := h.env.features s CPUID_LASS_Encoding
  have report : CPUID_LASS.run s = (.ok b,s) := readCPUIDFeature_run hb
  unfold Check_LASS_Violation
  spec_bind_with report
  spec_bind_with off
  spec_bind_with (show (get : Action RamState).run s = (.ok s,s) from rfl)
  cases b <;> rfl

theorem Machine.set_lam (h : Machine inst s) (v : Addr) :
    (Set_LAM_Canonical v).run s = (.ok v,s) := by
  have sup : X86.CR4.LAM_SUP.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 28 1),s) = _
    rw [h.cr4]; rfl
  have hz (i : Nat) (hi : 38 ≤ i) : s.CR3.extractLsb' i 1 = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    have b := Nat.lt_of_lt_of_le h.cr3 (Nat.pow_le_pow_right (by decide) hi)
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt b]
  have u48 : X86.CR3.LAM_U48.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR3.extractLsb' 62 1),s) = _
    rw [hz _ (by decide)]
  have u57 : X86.CR3.LAM_U57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR3.extractLsb' 61 1),s) = _
    rw [hz _ (by decide)]
  unfold Set_LAM_Canonical
  dsimp only
  split
  · spec_bind_with sup
    rfl
  · spec_bind_with u57
    spec_bind_with u48
    rfl

theorem Machine.align (h : Machine inst s) :
    Is_Alignment_Checking_Enabled.run s = (.ok false,s) := by
  have am : (X86.CR0.AM (exception := X86.Exception)).run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 18 1),s) = _
    rw [h.cr0]; rfl
  unfold Is_Alignment_Checking_Enabled
  spec_bind_with (show (get : Action RamState).run s = (.ok s,s) from rfl)
  spec_bind_with am
  cases s.CPL == 3 <;> rfl

theorem Machine.canonical (h : Machine inst s) (v : Addr) (n : Nat) (hn : 0 < n)
    (first : Is_Canonical_Wrt_Position v 48 = .ok true)
    (last : Is_Canonical_Wrt_Position (v + BitVec.ofNat 64 n - 1#64) 48 = .ok true)
    (ignore : Bool) :
    (Is_Canonical_Wrt_Paging_Mode v ((n : Int)*8) ignore).run s = (.ok true,s) := by
  have hp : s.CR0.extractLsb' 31 1 = 1 := by rw [h.cr0]; rfl
  have he : s.CR4.extractLsb' 5 1 = 1 := by rw [h.cr4]; rfl
  have hl : s.CR4.extractLsb' 12 1 = 0 := by rw [h.cr4]; rfl
  obtain ⟨b,hb⟩ := h.env.features s CPUID_LAM_Encoding
  have report : CPUID_LAM.run s = (.ok b,s) := readCPUIDFeature_run hb
  cases b with
  | false =>
    exact isCanonicalWrtPagingMode_run_of_position s v n hp he hl h.lme report hn first last ignore
  | true =>
    have pg : (X86.CR0.PG (exception := X86.Exception)).run s = (.ok (1#1),s) :=
      congrArg (fun x => (Except.ok x,s)) hp
    have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := congrArg (fun x => (Except.ok x,s)) he
    have la : X86.CR4.LA57.run s = (.ok (0#1),s) := congrArg (fun x => (Except.ok x,s)) hl
    have hnz : (n : Int)*8 ≠ 0 := by omega
    have hnn : 0 ≤ (n : Int)*8 := by omega
    unfold Is_Canonical_Wrt_Paging_Mode
    spec_bind_with pg
    spec_bind_with pae
    spec_bind_with (show (get : Action RamState).run s = (.ok s,s) from rfl)
    rw [h.lme]
    spec_bind_rfl!
    spec_bind_with report
    have div : (Std.Integer.Positive_Divide ((n : Int)*8) 8 : Action Int).run s =
        (.ok (n : Int),s) := by
      rw [stdPositiveDivide_eq_pure hnn (by decide),show (n : Int)*8/8 = n by omega]
      rfl
    have add : Std.Bits.Add_int (n := 64) v (n : Int) = .ok (v + BitVec.ofNat 64 n) := by
      rw [stdAddInt_eq_ok (n := 64) _ _ (by decide)]
      simp
    have sub : Std.Bits.Subtract_int (n := 64) (v + BitVec.ofNat 64 n) 1 =
        .ok (v + BitVec.ofNat 64 n - 1#64) := stdSubtractInt_eq_ok _ _ (by decide)
    simp only [hnz,beq_iff_eq,↓reduceIte]
    cases ignore
    · spec_bind_with (h.set_lam v)
      spec_bind_with div
      spec_bind_with (liftM_run_of_ok add s)
      spec_bind_with (liftM_run_of_ok sub s)
      spec_bind_with report
      spec_bind_with (h.set_lam _)
      spec_bind_with la
      spec_bind_with (liftM_run_of_ok first s)
      spec_bind_with (liftM_run_of_ok last s)
      rfl
    · spec_bind_rfl
      spec_bind_with div
      spec_bind_with (liftM_run_of_ok add s)
      spec_bind_with (liftM_run_of_ok sub s)
      spec_bind_with report
      spec_bind_rfl
      spec_bind_with la
      spec_bind_with (liftM_run_of_ok first s)
      spec_bind_with (liftM_run_of_ok last s)
      rfl

theorem Machine.canonical_low (h : Machine inst s) (v : Addr) (n : Nat)
    (hn : 0 < n) (hi : v.toNat + n ≤ 2^32) (ignore : Bool) :
    (Is_Canonical_Wrt_Paging_Mode v ((n : Int)*8) ignore).run s = (.ok true,s) := by
  apply h.canonical v n hn (isCanonicalWrtPosition48_run_of_low32 v (by omega))
  apply isCanonicalWrtPosition48_run_of_low32
  have hadd := addr_sum v n (by omega)
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

end Kernel.Proofs.Direct.PrepRam
