import Kernel.Proofs.UserFaultControl
import Kernel.Proofs.UserFaultFlags

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open X86.Runtime (Bits Unsigned)
open DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option pp.structureInstances false
set_option pp.maxSteps 350

def Synchronous (event : Vectored_Event_Type) : Prop :=
  event = .Hardware_Exception ∨ event = .Privileged_Software_Exception_INT1

def finished (s : BusCpu) (ss : Segment) (sp rip : Addr) : BusCpu :=
  {s with
    Default_Error_Code := 0
    Debug_Single_Step_Trap_Detected := false
    Debug_Task_Switch_Trap_Detected := false
    Debug_Breakpoint_Trap_Detected := false
    Debug_Breakpoints_Matched := 0
    RFLAGS := clearedFlags s.RFLAGS
    RIP := rip
    CS := kcs
    CPL := 0
    Branch_Taken := true
    SS := ss
    GPR := Vector.set s.GPR (gprIndex 4) sp}

variable {s : BusCpu} {event : Vectored_Event_Type}

theorem Synchronous.clear (h : Synchronous event) :
    (event == Vectored_Event_Type.Hardware_Exception or
      event == Vectored_Event_Type.Privileged_Software_Exception_INT1) = true := by
  rcases h with rfl | rfl <;> rfl

variable [inst : Bindings]

noncomputable def finish (event_type : Vectored_Event_Type) (interrupt_gate new_ss : Segment)
    (new_rsp target_offset return_ip : Addr) : Walk.Action Unit := do
    let gate_type := Segment_Type.System_Interrupt_Gate
    let mut new_cs := kcs
    Default_Error_Code.assign (← Std.Bits.Zero 32)

    Check_New_RIP new_cs target_offset

    if ((← Current_Mode) == Execution_Mode.Virtual_8086_Mode) then
      GS.assign (← Null_Segment (← get).GS)
      FS.assign (← Null_Segment (← get).FS)
      DS.assign (← Null_Segment (← get).DS)
      ES.assign (← Null_Segment (← get).ES)

    if ((← CET.Is_Shadow_Stack_Enabled (← get).CPL) and (← get).CPL == 3) then
      IA32_PL3_SSP.assign (← (do if (← get).IA32_EFER.LMA == 0b1 then pure (← Set_Canonical_Wrt_Paging_Mode (← get).SSP) else pure (← get).SSP))

    if (← CET.Is_Shadow_Stack_Enabled (Unsigned (← Segment_Descriptor.DPL.partial new_cs.descriptor))) then
      let mut new_ssp : SSP_Type := (← get).SSP
      let mut set_token_busy_bit : Bool := false

      if ((← get).IA32_EFER.LMA == 0b1 and (← Segment_Descriptor.IST.partial interrupt_gate.descriptor) != 0b000) then
        let index : Int := Unsigned (← Segment_Descriptor.IST.partial interrupt_gate.descriptor)
        let linear_address : Bits 64 := (← get).IA32_INTERRUPT_SSP_TABLE_ADDR + (index * 8)[0 +: 64]
        new_ssp := (← Linear_Mem_Read linear_address 64 true)
        set_token_busy_bit := true
      else
        if (Unsigned (← Segment_Descriptor.DPL.partial new_cs.descriptor) != (← get).CPL) then
          new_ssp := (← IA32_SSP (← Segment_Descriptor.DPL.partial new_cs.descriptor))
          set_token_busy_bit := true

      let shadow_stack_switch : Bool := Unsigned (← Segment_Descriptor.DPL.partial new_cs.descriptor) == (← get).CPL or (← get).CPL != 3 and decide (Unsigned (← Segment_Descriptor.DPL.partial new_cs.descriptor) < (← get).CPL)

      if set_token_busy_bit then
        let (_token, token_valid) ← CET.Get_And_Check_Token new_ssp shadow_stack_switch new_cs

        if (not token_valid) then
          liftM (Report_General_Protection_Exception (← Std.Bits.Zero 32))

      SSP.assign (← (do if shadow_stack_switch then pure (← CET.Shadow_Stack_Switch new_ssp (← Std.Bits.Zero_Extend (source_size := 16) (← get).CS.selector 64) return_ip new_cs) else pure new_ssp))

    if (← Is_End_Branch_Enabled (Unsigned (← Segment_Descriptor.DPL.partial new_cs.descriptor))) then
      CET.Set_Tracker_Status (Unsigned (← Segment_Descriptor.DPL.partial new_cs.descriptor))

    Clear_Debug_Single_Step_Traps
    if (event_type == Vectored_Event_Type.Hardware_Exception or event_type == Vectored_Event_Type.Privileged_Software_Exception_INT1) then
      modify ({ · with Debug_Breakpoint_Trap_Detected := false })
      modify ({ · with Debug_Breakpoints_Matched := (0b0000 : Bits 4) })
    RFLAGS.setTF 0b0
    if ((← Current_Mode) == Execution_Mode.Real_Address_Mode) then
      RFLAGS.setIF 0b0
      RFLAGS.setRF 0b0
      RFLAGS.setAC 0b0
    else
      if ((gate_type == Segment_Type.System_16Bit_Interrupt_Gate) || (gate_type == Segment_Type.System_Interrupt_Gate)) then
        RFLAGS.setIF 0b0

      RFLAGS.setVM 0b0
      RFLAGS.setRF 0b0
      RFLAGS.setNT 0b0

    if (← Is_Conforming_Code_Segment new_cs) then
      new_cs := { new_cs with selector := Segment_Selector.setRPL new_cs.selector (Runtime.BitSlice.get (← get).CPL 0 2) }

    Branch_Far new_cs target_offset
    Update_Stack_Pointer new_ss new_rsp

theorem finish_run (hc : Walk.Machine inst s) (priv : s.CPL = 0 ∨ s.CPL = 3)
    (ev : Synchronous event) (gate ss : Segment) (hss : ss.is_stack = some true)
    (sp rip ip : Addr) (low : rip.toNat < 2^32) :
    (finish event gate ss sp rip ip).run s = (.ok (),finished s ss sp rip) := by
  let z := {s with Default_Error_Code := 0}
  let a := {z with Debug_Single_Step_Trap_Detected := false, Debug_Task_Switch_Trap_Detected := false}
  let b := {a with Debug_Breakpoint_Trap_Detected := false,Debug_Breakpoints_Matched := 0}
  let t := {b with RFLAGS := Runtime.setSlice b.RFLAGS 8 1 0}
  let u := {b with RFLAGS := clearedFlags b.RFLAGS}
  have hz : Walk.Machine inst z :=
    ⟨⟨hc.cr0,hc.pat,hc.deft,hc.fixed,hc.base,hc.mask⟩,
      hc.env,hc.cr4,hc.nxe,hc.lme,hc.lma,hc.cr3⟩
  have ht : Walk.Machine inst t :=
    ⟨⟨hc.cr0,hc.pat,hc.deft,hc.fixed,hc.base,hc.mask⟩,
      hc.env,hc.cr4,hc.nxe,hc.lme,hc.lma,hc.cr3⟩
  have hu : Walk.Machine inst u :=
    ⟨⟨hc.cr0,hc.pat,hc.deft,hc.fixed,hc.base,hc.mask⟩,
      hc.env,hc.cr4,hc.nxe,hc.lme,hc.lma,hc.cr3⟩
  have old : (CET.Is_Shadow_Stack_Enabled z.CPL).run z = (.ok false,z) := by
    change (CET.Is_Shadow_Stack_Enabled s.CPL).run z = _
    rcases priv with p | p
    · rw [p]; exact shadow0 hz
    · rw [p]; exact shadow3 hz
  have dpl : (Segment_Descriptor.DPL.partial kcs.descriptor :
      Walk.Action (BitVec 2)).run z = (.ok 0,z) := rfl
  unfold finish
  spec_bind_rfl
  spec_bind_with (show (Default_Error_Code.assign 0).run s = (.ok (),z) from rfl)
  spec_bind_with (check_pc hz rip low)
  spec_bind_with (mode hz)
  spec_bind_with (get_run z)
  spec_bind_with old
  spec_bind_with (get_run z)
  spec_bind_with dpl
  spec_bind_with (shadow0 hz)
  spec_bind_with dpl
  spec_bind_with (endbranch hz)
  spec_bind_with (show Clear_Debug_Single_Step_Traps.run z = (.ok (),a) from rfl)
  rw [ev.clear]
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (show (RFLAGS.setTF 0).run b = (.ok (),t) from rfl)
  spec_bind_with (mode ht)
  let ti := {t with RFLAGS := Runtime.setSlice t.RFLAGS 9 1 0}
  let tv := {ti with RFLAGS := Runtime.setSlice ti.RFLAGS 17 1 0}
  let tr := {tv with RFLAGS := Runtime.setSlice tv.RFLAGS 16 1 0}
  spec_bind_with (show (RFLAGS.setIF 0).run t = (.ok (),ti) from rfl)
  spec_bind_with (show (RFLAGS.setVM 0).run ti = (.ok (),tv) from rfl)
  spec_bind_with (show (RFLAGS.setRF 0).run tv = (.ok (),tr) from rfl)
  spec_bind_with (show (RFLAGS.setNT 0).run tr = (.ok (),u) from rfl)
  spec_bind_with (liftM_run_of_ok (show Is_Conforming_Code_Segment kcs = .ok false from rfl) u)
  spec_bind_with (branch hu rip)
  exact set_stack (s := {u with CS := kcs,RIP := rip,Branch_Taken := true,CPL := 0})
    rfl hc.lma ss hss sp

end Kernel.Proofs.Direct.UserFault
