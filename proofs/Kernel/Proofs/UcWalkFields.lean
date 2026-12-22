import Kernel.Proofs.WalkPermission

namespace Kernel.Proofs.Direct.UcWalk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def leaf (x : Addr) : Prop :=
  2^63 ≤ x.toNat ∧ x.toNat < 2^63 + 2^46 ∧ x.toNat % 4096 = 0x7b

structure Path (m : Ram) (cr3 v p : Addr) : Prop where
  root : cr3.toNat % 4096 = 0
  levels : ∃ a b c d,
    WordAt m (slot cr3 (index v 39)) a ∧ control a ∧
    WordAt m (slot a (index v 30)) b ∧ control b ∧
    WordAt m (slot b (index v 21)) c ∧ control c ∧
    WordAt m (slot c (index v 12)) d ∧ leaf d ∧
    target d v = p ∧
    (slot cr3 (index v 39)).toNat + 8 ≤ statusPort.toNat ∧
    (slot a (index v 30)).toNat + 8 ≤ statusPort.toNat ∧
    (slot b (index v 21)).toNat + 8 ≤ statusPort.toNat ∧
    (slot c (index v 12)).toNat + 8 ≤ statusPort.toNat

structure LeafFields (x : Addr) : Prop where
  p : x.extractLsb' 0 1 = 1
  rw : x.extractLsb' 1 1 = 1
  us : x.extractLsb' 2 1 = 0
  pwt : x.extractLsb' 3 1 = 1
  pcd : x.extractLsb' 4 1 = 1
  a : x.extractLsb' 5 1 = 1
  dirty : x.extractLsb' 6 1 = 1
  pat : x.extractLsb' 7 1 = 0
  restart : x.extractLsb' 11 1 = 0
  xd : x.extractLsb' 63 1 = 1
  low : x.extractLsb' 0 8 = 0x7b

theorem leaf.fields {x : Addr} (h : leaf x) : LeafFields x := by
  obtain ⟨lo,hi,flags⟩ := h
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb',BitVec.toNat_ofNat,BitVec.reduceToNat,Nat.shiftRight_eq_div_pow] <;> omega

theorem leaf.target_eq {x : Addr} (h : leaf x) (v : Addr) :
    (target x v).toNat = 4096 * ((x.toNat - 2^63) / 4096) + v.toNat % 4096 := by
  obtain ⟨lo,hi,_⟩ := h
  change (BitVec.ofNat 64 (((BitVec.ofNat 52 (0 + (x.extractLsb' 12 40).toNat)).toNat <<< 12)
    + (v.extractLsb' 0 12).toNat)).toNat = _
  simp only [BitVec.toNat_ofNat,BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega

theorem leaf.fits [inst : Bindings] {x : Addr} (h : leaf x) (s : BusCpu) (hw : Width inst) :
    (fitsAction x).run s = (.ok true,s) := by
  have block : x.extractLsb' 46 6 = 0 := by
    obtain ⟨lo,hi,_⟩ := h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb',BitVec.toNat_ofNat,BitVec.reduceToNat,Nat.shiftRight_eq_div_pow]
    omega
  have hz (i n : Nat) (hi : i + n ≤ 6) : x.extractLsb' (46 + i) n = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have eq := congrArg (fun b : BitVec 6 => b.getLsbD (i + j)) block
    simpa [BitVec.getLsbD_extractLsb',hj,show i + j < 6 by omega,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using eq
  unfold fitsAction
  rw [specM_bind_run _ _ (max_read s hw)]
  have w : 46 ≤ inst.processor.config.Max_Physical_Address ∧
      inst.processor.config.Max_Physical_Address ≤ 52 := hw
  generalize inst.processor.config.Max_Physical_Address = n at w ⊢
  rcases width_cases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' (46 + 0) 6),s) = _
      rw [hz 0 6 (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' (46 + 1) 5),s) = _
      rw [hz 1 5 (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' (46 + 2) 4),s) = _
      rw [hz 2 4 (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' (46 + 3) 3),s) = _
      rw [hz 3 3 (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' (46 + 4) 2),s) = _
      rw [hz 4 2 (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' (46 + 5) 1),s) = _
      rw [hz 5 1 (by decide)]
    · rfl
  · refine (specM_bind_run _ _ (t := s) (value := 0) ?_).trans ?_
    · change (Except.ok (x.extractLsb' (46 + 6) 0),s) = _
      rw [hz 6 0 (by decide)]
    · rfl

def raw (l : Address_Translation) (p : Addr) : Translation :=
  { Walk.translated l p with is_execute_disabled := true, page_pat_pcd_pwt := 3 }

def result (l : Address_Translation) (p : Addr) : Translation :=
  { Walk.translated l p with
    is_execute_disabled := true
    page_pat_pcd_pwt := 3
    memory_type := .Memory_Type_Strong_Uncacheable }

variable {s : BusCpu} {l : Address_Translation}

theorem allowed (hc : s.CR0 = 0x80010033#64) (hs : Supervisor l)
    (access : Memory_Access_Type) (kind : access = .Memory_Read ∨ access = .Memory_Write)
    (p : Addr) :
    (Check_Supervisor_Mode_Access_Permission (raw l p) l access).run s = (.ok true,s) := by
  unfold Check_Supervisor_Mode_Access_Permission
  rw [hs.shadow]
  rcases kind with rfl|rfl
  · rfl
  · have wp : (X86.CR0.WP (exception := X86.Exception)).run s = (.ok (1#1),s) := by
      change (Except.ok (BitVec.extractLsb' 16 1 s.CR0),s) = _
      rw [hc]
      rfl
    spec_bind_with wp
    rfl

theorem authorize (hc : s.CR0 = 0x80010033#64) (hs : Supervisor l)
    (access : Memory_Access_Type) (kind : access = .Memory_Read ∨ access = .Memory_Write)
    (p : Addr) :
    (do if (← Is_User_Mode_Access l) then
          pure (← Check_User_Mode_Access_Permission (raw l p) l access)
        else pure (← Check_Supervisor_Mode_Access_Permission (raw l p) l access) :
      Action Bool).run s = (.ok true,s) := by
  spec_bind_with (liftM_run_of_ok hs.priv s)
  exact allowed hc hs access kind p

theorem permission (hc : s.CR0 = 0x80010033#64) (hs : Supervisor l)
    (access : Memory_Access_Type) (kind : access = .Memory_Read ∨ access = .Memory_Write)
    (p : Addr) :
    (Check_Access_Rights_Permission (raw l p) l access).run s = (.ok (),s) := by
  unfold Check_Access_Rights_Permission
  spec_bind_with (liftM_run_of_ok hs.priv s)
  spec_bind_with (allowed hc hs access kind p)
  rfl

theorem ad_set [Bindings] (s : BusCpu) (la pa : Addr) (pat : BitVec 3)
    (level : Paging_Level_Type) (dirty : Bool) :
    (Page_AD_Bit_Update la pa pat 0x7b level dirty).run s = (.ok (),s) := by
  cases dirty <;> rfl

end Kernel.Proofs.Direct.UcWalk
