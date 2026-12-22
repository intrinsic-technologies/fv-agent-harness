import Harness.Proofs.IrqCsReads

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

open X86 X86.Machine X86.Runtime X86.Helpers
open scoped X86.Machine.Hardware

variable (s : ICpu) (a : Bool) (lo hi : BitVec 64)

theorem linearSegmentRead (c : Segment) (ip : BitVec 64) :
    Compute_Linear_Address (σ := Kernel.Spec.Uart.Bus) (masked s a lo hi).CS ip c =
      Compute_Linear_Address (filled s lo hi).CS ip c := by
  simp only [Compute_Linear_Address, baseRead, systemRead]
  rfl

theorem dataRead :
    Is_Data_Segment (masked s a lo hi).CS =
      Is_Data_Segment (filled s lo hi).CS := by
  simp only [Is_Data_Segment, SRead, CodeRead]

theorem segmentTypeRead :
    Get_Segment_Type (masked s a lo hi).CS =
      Get_Segment_Type (filled s lo hi).CS := by
  simp only [Get_Segment_Type, Is_Conforming_Code_Segment, Is_Non_Conforming_Code_Segment,
    Is_Code_Segment, dataRead, CodeRead, SRead, ConformingRead, typeRead]

theorem violationRead [Config.Value.Feature_4G_Limit_Treated_As_Flat_Segment]
    (x : BitVec 64) (n : Int) :
    Is_Segment_Limit_Violation (masked s a lo hi).CS x n =
      Is_Segment_Limit_Violation (filled s lo hi).CS x n := by
  simp only [Is_Segment_Limit_Violation, limitRead, baseRead, GRead, DRead, dataRead,
    ConformingRead]

theorem checkLimitRead [Config.Value.Feature_4G_Limit_Treated_As_Flat_Segment]
    (x : BitVec 64) (n : Int) :
    Check_Segment_Limit (σ := Kernel.Spec.Uart.Bus) (masked s a lo hi).CS x n =
      Check_Segment_Limit (filled s lo hi).CS x n := by
  simp only [Check_Segment_Limit, violationRead, segmentTypeRead, systemRead]
  rfl

theorem checkTargetRead [Config.Value.Feature_4G_Limit_Treated_As_Flat_Segment] [Get_CPUID_Value.Binding Kernel.Spec.Uart.Bus]
    (x : BitVec 64) :
    Check_New_RIP (σ := Kernel.Spec.Uart.Bus) (masked s a lo hi).CS x =
      Check_New_RIP (filled s lo hi).CS x := by
  simp only [Check_New_RIP, modeRead, checkLimitRead]

theorem pushRead [Config.Value.Feature_4G_Limit_Treated_As_Flat_Segment] [Get_CPUID_Value.Binding Kernel.Spec.Uart.Bus]
    [Physical_Mem_Write.Binding Kernel.Spec.Uart.Bus] [Translate_Linear_To_Physical.Semantics Kernel.Spec.Uart.Bus]
    (stack : Segment) (rsp : BitVec 64) (n w : Int) (v : Bits n) (lass : Bool) :
    Push_Stack (σ := Kernel.Spec.Uart.Bus) stack rsp (masked s a lo hi).CS n w v lass =
      Push_Stack stack rsp (filled s lo hi).CS n w v lass := by
  simp only [Push_Stack, modeRead, translateRead]
  rfl

theorem tokenRead [CET.Shadow_Stack_Read.Binding Kernel.Spec.Uart.Bus] [CET.Shadow_Stack_Write.Binding Kernel.Spec.Uart.Bus]
    (ssp : SSP_Type) (push : Bool) :
    CET.Get_And_Check_Token (σ := Kernel.Spec.Uart.Bus) ssp push (masked s a lo hi).CS =
      CET.Get_And_Check_Token ssp push (filled s lo hi).CS := by
  simp only [CET.Get_And_Check_Token, modeRead]

theorem shadowRead [Get_CPUID_Value.Binding Kernel.Spec.Uart.Bus] (ssp : SSP_Type) :
    CET.Is_Valid_Shadow_Stack_Address (σ := Kernel.Spec.Uart.Bus) ssp (masked s a lo hi).CS =
      CET.Is_Valid_Shadow_Stack_Address ssp (filled s lo hi).CS := by
  simp only [CET.Is_Valid_Shadow_Stack_Address, modeRead]

theorem shadowSwitchRead [CET.Shadow_Stack_Write.Binding Kernel.Spec.Uart.Bus]
    (ssp : SSP_Type) (c ip : BitVec 64) :
    CET.Shadow_Stack_Switch (σ := Kernel.Spec.Uart.Bus) ssp c ip (masked s a lo hi).CS =
      CET.Shadow_Stack_Switch ssp c ip (filled s lo hi).CS := by
  simp only [CET.Shadow_Stack_Switch, modeRead]

theorem expectedRead [Get_CPUID_Value.Binding Kernel.Spec.Uart.Bus] (ip c lip sp : BitVec 64) :
    CET.Check_Expected_Target (σ := Kernel.Spec.Uart.Bus) (masked s a lo hi).CS ip c lip sp =
      CET.Check_Expected_Target (filled s lo hi).CS ip c lip sp := by
  simp only [CET.Check_Expected_Target, linearSelfRead, shadowRead]
  rfl

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
