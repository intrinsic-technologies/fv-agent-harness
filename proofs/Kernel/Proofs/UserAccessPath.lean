import Kernel.Proofs.UserAccessFault
import Kernel.Proofs.SlotUcPath

namespace Kernel.Proofs.Direct.UserAccess

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 7000000
set_option pp.maxSteps 420

theorem permission {s : BusCpu} {l : Address_Translation}
    (hu : User l) (tr : Translation) (access : Memory_Access_Type) (allowed : Bool)
    (mode : tr.is_user_mode_address = allowed)
    (rw : tr.is_write_allowed = true) (xd : allowed = true → tr.is_execute_disabled = false) :
    (Check_User_Mode_Access_Permission tr l access).run s = (.ok allowed,s) := by
  unfold Check_User_Mode_Access_Permission
  rw [hu.shadow,mode,rw]
  cases allowed
  · cases access <;> rfl
  · rw [xd rfl]
    cases access <;> try rfl
    spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
    cases s.IA32_EFER.NXE == 1 <;> rfl

theorem authorize {s : BusCpu} {l : Address_Translation}
    (hu : User l) (tr : Translation) (access : Memory_Access_Type) (allowed : Bool)
    (mode : tr.is_user_mode_address = allowed)
    (rw : tr.is_write_allowed = true) (xd : allowed = true → tr.is_execute_disabled = false) :
    (do if (← Is_User_Mode_Access l) then
          pure (← Check_User_Mode_Access_Permission tr l access)
        else pure (← Check_Supervisor_Mode_Access_Permission tr l access) :
      Action Bool).run s = (.ok allowed,s) := by
  spec_bind_with (liftM_run_of_ok hu.priv s)
  exact permission hu tr access allowed mode rw xd

def KernelPath (m : Ram) (root v p : Addr) (device : Bool) : Prop :=
  if device then SlotUc.Path m root v p else SlotSupervisor.Path m root v p

def hugeTarget (leaf v : Addr) : Addr :=
  Runtime.concatBits (leftSize := 43) (rightSize := 21)
    (Runtime.concatBits (leftSize := 12) (rightSize := 31) 0 (leaf.extractLsb' 21 31))
    (v.extractLsb' 0 21)

def Link (x : Addr) : Prop := x.toNat < 2^46 ∧ x.toNat % 4096 = 0x27
def SmallLeaf (x : Addr) : Prop := x.toNat < 2^46 ∧ x.toNat % 4096 = 0x67
def LargeLeaf (x : Addr) : Prop := x.toNat < 2^46 ∧ x.toNat % 2097152 = 0xe7

structure EntryFields (x : Addr) (ps : BitVec 1) (lo : BitVec 8) : Prop where
  p : x.extractLsb' 0 1 = 1
  rw : x.extractLsb' 1 1 = 1
  us : x.extractLsb' 2 1 = 1
  pwt : x.extractLsb' 3 1 = 0
  pcd : x.extractLsb' 4 1 = 0
  a : x.extractLsb' 5 1 = 1
  size : x.extractLsb' 7 1 = ps
  restart : x.extractLsb' 11 1 = 0
  xd : x.extractLsb' 63 1 = 0
  low : x.extractLsb' 0 8 = lo

local macro "flags" : tactic => `(tactic| (
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.reduceToNat,
      Nat.shiftRight_eq_div_pow] <;> omega))

theorem Link.fields {x : Addr} (h : Link x) : EntryFields x 0 0x27 := by
  obtain ⟨_,_⟩ := h
  flags

theorem SmallLeaf.fields {x : Addr} (h : SmallLeaf x) : EntryFields x 0 0x67 := by
  obtain ⟨_,_⟩ := h
  flags

theorem LargeLeaf.fields {x : Addr} (h : LargeLeaf x) :
    EntryFields x 1 0xe7 ∧ x.extractLsb' 12 1 = 0 ∧ x.extractLsb' 13 8 = 0 := by
  obtain ⟨_,_⟩ := h
  constructor
  · flags
  · flags

structure Mapped (m : Ram) (root v p : Addr) : Prop where
  aligned : root.toNat % 4096 = 0
  levels : ∃ a b c,
    TableRead m root v 39 a ∧ Link a ∧
    TableRead m a v 30 b ∧ Link b ∧
    TableRead m b v 21 c ∧
    ((Link c ∧ ∃ d, TableRead m c v 12 d ∧ SmallLeaf d ∧ target d v = p) ∨
      (LargeLeaf c ∧ hugeTarget c v = p))

def userTranslation (l : Address_Translation) (p : Addr) : Translation :=
  { translated l p with is_user_mode_address := true }

def userWB (l : Address_Translation) (p : Addr) : Translation :=
  { userTranslation l p with memory_type := .Memory_Type_Write_Back }

theorem protectUser (s : BusCpu) (hcr : s.CR4 = 0x620#64) (linear : Address_Translation)
    (access : Memory_Access_Type) (key : BitVec 4) :
    (Check_Protection_Key_Access_Violation linear access key true).run s = (.ok (),s) := by
  have off : X86.CR4.PKE.run s = (.ok (0#1),s) := by
    change (Except.ok (BitVec.extractLsb' 22 1 s.CR4),s) = _
    rw [hcr]; rfl
  unfold Check_Protection_Key_Access_Violation
  split
  · rfl
  · dsimp only
    spec_bind_with off
    rfl

theorem adSmall [Bindings] (s : BusCpu) (la pa : Addr) (pat : BitVec 3)
    (level : Paging_Level_Type) (dirty : Bool) :
    (Page_AD_Bit_Update la pa pat 0x67 level dirty).run s = (.ok (),s) := by
  cases dirty <;> rfl

theorem adLarge [Bindings] (s : BusCpu) (la pa : Addr) (pat : BitVec 3)
    (level : Paging_Level_Type) (dirty : Bool) :
    (Page_AD_Bit_Update la pa pat 0xe7 level dirty).run s = (.ok (),s) := by
  cases dirty <;> rfl

end Kernel.Proofs.Direct.UserAccess
