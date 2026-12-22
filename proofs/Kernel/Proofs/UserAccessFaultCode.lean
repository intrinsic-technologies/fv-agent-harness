import Kernel.Proofs.UserAccessLinear

namespace Kernel.Proofs.Direct.UserAccess

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option pp.maxSteps 420

structure User (l : Address_Translation) : Prop where
  priv : Is_User_Mode_Access l = .ok true
  shadow : l.is_shadow_stack_access = false

def code (access : Memory_Access_Type) (absent : Bool) : Page_Fault_Error_Code :=
  let x := Page_Fault_Error_Code.setP 0 (if absent then 0 else 1)
  let x := Page_Fault_Error_Code.setW_R x
    (if (access == .Memory_Write) || (access == .Memory_Read_Modify_Write) then 1 else 0)
  let x := Page_Fault_Error_Code.setU_S x 1
  let x := Page_Fault_Error_Code.setRSVD x 0
  let x := if access == .Memory_Execute then Page_Fault_Error_Code.setI_D x 1 else x
  let x := Page_Fault_Error_Code.setPK x 0
  let x := Page_Fault_Error_Code.setSS x 0
  let x := Page_Fault_Error_Code.setHLAT x 0
  Page_Fault_Error_Code.setSGX x 0

def pf (addr : Addr) (access : Memory_Access_Type) (absent : Bool) : Fault :=
  .raised (.Exception_Info ⟨PF_Exception,addr,code access absent⟩)

theorem faultCode {s : BusCpu} {l : Address_Translation}
    (c4 : s.CR4 = 0x620#64) (nx : s.IA32_EFER.NXE = 1) (hu : User l)
    (access : Memory_Access_Type) (absent : Bool) :
    (Calculate_Page_Fault_Error_Code l access absent false false false false).run s =
      (.ok (code access absent),s) := by
  have smep : X86.CR4.SMEP.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 20 1),s) = _
    rw [c4]; rfl
  have pae : X86.CR4.PAE.run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 5 1),s) = _
    rw [c4]; rfl
  unfold Calculate_Page_Fault_Error_Code
  rw [hu.priv,hu.shadow]
  cases access
  · rfl
  · rfl
  · rfl
  · spec_bind_rfl!
    spec_bind_rfl!
    spec_bind_rfl!
    spec_bind_rfl!
    spec_bind_rfl!
    spec_bind_with smep
    spec_bind_with pae
    spec_bind_with (show (get : Action BusCpu).run s = (.ok s,s) from rfl)
    rw [nx]
    rfl

theorem denied {s : BusCpu} {l : Address_Translation}
    (c4 : s.CR4 = 0x620#64) (nx : s.IA32_EFER.NXE = 1) (hu : User l)
    {tr : Translation} (kernel : tr.is_user_mode_address = false)
    (access : Memory_Access_Type) :
    (Check_Access_Rights_Permission tr l access).run s =
      (.error (pf l.linear_address access false),s) := by
  have check : (Check_User_Mode_Access_Permission tr l access).run s = (.ok false,s) := by
    unfold Check_User_Mode_Access_Permission
    rw [hu.shadow,kernel]
    cases access <;> rfl
  unfold Check_Access_Rights_Permission
  rw [hu.priv]
  spec_bind_rfl!
  spec_bind_with check
  spec_bind_with (faultCode c4 nx hu access false)
  rfl

end Kernel.Proofs.Direct.UserAccess
