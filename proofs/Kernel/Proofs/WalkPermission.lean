import Kernel.Proofs.WalkChecks
import Kernel.Proofs.Features

namespace Kernel.Proofs.Direct.Walk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Controls (b : Bindings) (s : BusCpu) : Prop where
  width : Width b
  smrr : Prelude.SMRRUnblocked b s
  cet : ∃ v, Prelude.ReportsCPUFeature b.processor s CPUID_CET_SS_Encoding v
  cr0 : s.CR0 = 0x80010033#64
  cr4 : s.CR4 = 0x620#64
  nxe : s.IA32_EFER.NXE = 1
  lme : s.IA32_EFER.LME = 1

def translated (l : Address_Translation) (p : Addr) : Translation where
  size_in_bytes := l.num_bytes
  linear_address := l.linear_address
  guest_physical_address := p
  physical_address := p
  is_write_allowed := true
  is_user_mode_address := false
  is_execute_disabled := false
  is_shadow_stack_address := false
  is_guest_physical_address_valid := false
  page_pat_pcd_pwt := 0
  memory_type := .Memory_Type_Unknown

structure Supervisor (l : Address_Translation) : Prop where
  priv : Is_User_Mode_Access l = .ok false
  shadow : l.is_shadow_stack_access = false

theorem Supervisor.of_cpl {l : Address_Translation} (h : l.translation_cpl = 0)
    (ns : l.is_shadow_stack_access = false) : Supervisor l := by
  refine ⟨?_,ns⟩
  unfold Is_User_Mode_Access
  rw [h]
  rfl

theorem Supervisor.implicitAccess {l : Address_Translation} (h : l.is_implicit_supervisor_mode_access = true)
    (ns : l.is_shadow_stack_access = false) : Supervisor l := by
  refine ⟨?_,ns⟩
  unfold Is_User_Mode_Access
  rw [h]
  cases l.translation_cpl == 3 <;> rfl

theorem sup_access {s : BusCpu} {l : Address_Translation}
    (hc : s.CR0 = 0x80010033#64) (nx : s.IA32_EFER.NXE = 1)
    (hs : Supervisor l) (access : Memory_Access_Type) (p : Addr) :
    (Check_Supervisor_Mode_Access_Permission (translated l p) l access).run s = (.ok true,s) := by
  have wp : (X86.CR0.WP (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (BitVec.extractLsb' 16 1 s.CR0),s) = _
    rw [hc]
    rfl
  unfold Check_Supervisor_Mode_Access_Permission
  rw [hs.shadow]
  cases access
  · rfl
  · spec_bind_with wp
    rfl
  · spec_bind_with wp
    rfl
  · spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
    rw [nx]
    rfl

theorem authorization {s : BusCpu} {l : Address_Translation}
    (hc : s.CR0 = 0x80010033#64) (nx : s.IA32_EFER.NXE = 1)
    (hs : Supervisor l) (access : Memory_Access_Type) (p : Addr) :
    (do if (← Is_User_Mode_Access l) then
          pure (← Check_User_Mode_Access_Permission (translated l p) l access)
        else pure (← Check_Supervisor_Mode_Access_Permission (translated l p) l access) :
      Action Bool).run s = (.ok true,s) := by
  rw [hs.priv]
  spec_bind_with (show (liftM (Except.ok false : Except (Runtime.Error Empty) Bool) : Action Bool).run s =
    (.ok false,s) from rfl)
  exact sup_access hc nx hs access p

theorem rights {s : BusCpu} {l : Address_Translation}
    (hc : s.CR0 = 0x80010033#64) (nx : s.IA32_EFER.NXE = 1)
    (hs : Supervisor l) (access : Memory_Access_Type) (p : Addr) :
    (Check_Access_Rights_Permission (translated l p) l access).run s = (.ok (),s) := by
  unfold Check_Access_Rights_Permission
  rw [hs.priv]
  spec_bind_with (show (liftM (Except.ok false : Except (Runtime.Error Empty) Bool) : Action Bool).run s =
    (.ok false,s) from rfl)
  spec_bind_with (sup_access hc nx hs access p)
  rfl

theorem bool_no (x : Bool) : strictAnd x false = false := by cases x <;> rfl

end Kernel.Proofs.Direct.Walk
