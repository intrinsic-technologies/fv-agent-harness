import Kernel.Proofs.UserFaultSave

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open X86.Runtime (Bits Unsigned assignSlice)
open DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option pp.structureInstances false
set_option pp.maxSteps 280

def afterGates (s : BusCpu) : BusCpu :=
  {s with oracle := oracleSkip s.oracle 1008
          traceEventsRev := List.replicate 3 ("isa.memory","load") ++ s.traceEventsRev}

theorem afterGates_eq (s : BusCpu) :
    afterGates s = afterLinear (afterLinear (afterLinear s)) := by
  simp only [afterGates,afterLinear,oracleSkip_oracleSkip]
  rfl

theorem stage_eq (s : BusCpu) (err : BitVec 32) :
    beforeSave s err = {dataAccess (afterGates s) "load" with Default_Error_Code := err} := by
  rw [afterGates_eq]
  exact beforeSave_eq s err

variable {s : BusCpu} {event : Vectored_Event_Type}

theorem target_low : ∀ v : Fin 32, (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v).toNat < 2^32 := by decide

theorem selector_check (ss : Segment) : ∃ b, Is_Null_Segment_Selector ss.selector = .ok b := by
  unfold Is_Null_Segment_Selector
  rw [stdIsZero_eq_ok (n := 13) _ (by decide)]
  simp only [stdIsZero_eq_ok (n := 1) _ (by decide)]
  exact ⟨_,rfl⟩

theorem no_invalid (b : Bool) : (not b and not true) = false := by cases b <;> rfl

theorem Synchronous.limit_bit (ev : Synchronous event) :
    Bit (not ((event == Vectored_Event_Type.Software_Interrupt_INTn) ||
      (event == Vectored_Event_Type.Software_Exception_INT3_Or_INTO))) = .ok 1 := by
  rcases ev with rfl | rfl <;> rfl

def ext (event : Vectored_Event_Type) : BitVec 1 :=
  if event == .Privileged_Software_Exception_INT1 then 1 else 0

theorem Synchronous.external_bit (ev : Synchronous event) :
    Bit (event == Vectored_Event_Type.External_Interrupt or
      event == Vectored_Event_Type.Non_Maskable_Interrupt or
      event == Vectored_Event_Type.Privileged_Software_Exception_INT1) = .ok (ext event) := by
  rcases ev with rfl | rfl <;> rfl

theorem reset_default (s : BusCpu) (k : BitVec 32) :
    (Default_Error_Code.assign k).run (dataAccess (afterGates s) "load") = (.ok (),beforeSave s k) := by
  rw [stage_eq]
  rfl

theorem set_ext (s : BusCpu) (v : BitVec 1) :
    (Default_Error_Code.setEXT v).run (dataAccess (afterGates s) "load") =
      (.ok (),beforeSave s (Runtime.setSlice s.Default_Error_Code 0 1 v)) := by
  rw [stage_eq]
  rfl

theorem set_ext_after (s : BusCpu) (k : BitVec 32) (v : BitVec 1) :
    (Default_Error_Code.setEXT v).run (beforeSave s k) =
      (.ok (),beforeSave s (Runtime.setSlice k 0 1 v)) := rfl

theorem selector_error (ss : Segment) :
    ∃ k, Get_Error_Code_From_Selector (nullDataSegment ss).selector = .ok k := by
  rw [show (nullDataSegment ss).selector = 0 from rfl]
  exact ⟨_,rfl⟩

variable [inst : Bindings]

noncomputable def sizedSave (event_type : Vectored_Event_Type) (interrupt_gate new_ss : Segment)
    (top flags_to_save return_ip : Addr) (push_error_code : Bool) (error_code : BitVec 32)
    (target_offset : Addr) (is_stack_switch : Bool) (target_segment_size : Int) :
    Walk.Action Unit := do
    let new_cs := kcs
    let mut new_rsp := top
    if ((← Current_Mode) == Execution_Mode.Virtual_8086_Mode) then
      if (Segment_Selector.RPL new_cs.selector != 0b00) then
        liftM (Report_General_Protection_Exception (← Get_Event_Error_Code_From_Selector event_type new_cs.selector))

      if ((← Is_Conforming_Code_Segment new_cs) or (← Segment_Descriptor.DPL.partial new_cs.descriptor) == 0b11) then
        liftM (Report_General_Protection_Exception (← Get_Event_Error_Code_From_Selector event_type new_cs.selector))

      match target_segment_size with
      | 16 => do
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 (← get).GS.selector false)
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 (← get).FS.selector false)
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 (← get).DS.selector false)
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 (← get).ES.selector false)
      | 32 => do
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 (← Std.Bits.Zero_Extend (source_size := 16) (← get).GS.selector 32) false)
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 (← Std.Bits.Zero_Extend (source_size := 16) (← get).FS.selector 32) false)
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 (← Std.Bits.Zero_Extend (source_size := 16) (← get).DS.selector 32) false)
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 (← Std.Bits.Zero_Extend (source_size := 16) (← get).ES.selector 32) false)
      | _ => do
        Std.Unreachable

    match target_segment_size with
    | 16 => do
      if is_stack_switch then
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 (← get).SS.selector false)
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 (Runtime.BitSlice.get (← RSP) 0 16) false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 flags_to_save[0 +: 16] false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 (← get).CS.selector false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 return_ip[0 +: 16] false)
      if push_error_code then
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 16 16 error_code[0 +: 16] false)
    | 32 => do
      if is_stack_switch then
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 (← Std.Bits.Zero_Extend (source_size := 16) (← get).SS.selector 32) false)
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 (Runtime.BitSlice.get (← RSP) 0 32) false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 flags_to_save[0 +: 32] false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 (← Std.Bits.Zero_Extend (source_size := 16) (← get).CS.selector 32) false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 return_ip[0 +: 32] false)
      if push_error_code then
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 32 32 error_code false)
    | 64 => do
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 64 64 (← Std.Bits.Zero_Extend (source_size := 16) (← get).SS.selector 64) false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 64 64 (← RSP) false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 64 64 flags_to_save false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 64 64 (← Std.Bits.Zero_Extend (source_size := 16) (← get).CS.selector 64) false)
      new_rsp := (← Push_Stack new_ss new_rsp new_cs 64 64 return_ip false)
      if push_error_code then
        new_rsp := (← Push_Stack new_ss new_rsp new_cs 64 64 (← Std.Bits.Zero_Extend (source_size := 32) error_code 64) false)
    | _ => do
      Std.Unreachable
    finish event_type interrupt_gate new_ss new_rsp target_offset return_ip

theorem sized64 (hc : Walk.Machine inst s) (ev : Vectored_Event_Type) (gate ss : Segment)
    (top flags ip : Addr) (push : Bool) (code : BitVec 32) (rip : Addr) (switch : Bool) :
    (sizedSave ev gate ss top flags ip push code rip switch 64).run s =
      (save64 ev gate ss top flags ip push code rip).run s := by
  unfold sizedSave
  spec_bind_with (mode hc)
  rfl

noncomputable def switchStack (event_type : Vectored_Event_Type) (interrupt_gate : Segment)
    (flags_to_save return_ip : Addr) (push_error_code : Bool) (error_code : BitVec 32)
    (target_offset : Addr) : Walk.Action Unit := do
    let new_cs := kcs
    let is_stack_switch : Bool ← do
      if not (← Is_Null_Segment_Selector (← get).SS.selector) and not (← Runtime.readInitialized (← get).SS.descriptor_valid) then
        pure true
      else
        if (← Is_Non_Conforming_Code_Segment new_cs) then
          pure (decide (Unsigned (← Segment_Descriptor.DPL.partial new_cs.descriptor) < (← get).CPL))
        else
          pure false

    let mut new_ss : Segment := (← get).SS
    let mut new_rsp : Bits 64 ← RSP
    let tss_limit_ext : Runtime.Bit ← Bit (not ((event_type == Vectored_Event_Type.Software_Interrupt_INTn) || (event_type == Vectored_Event_Type.Software_Exception_INT3_Or_INTO)))

    if ((← get).IA32_EFER.LMA == 0b1 and (← Segment_Descriptor.IST.partial interrupt_gate.descriptor) != 0b000) then
      let index : Int := Unsigned (← Segment_Descriptor.IST.partial interrupt_gate.descriptor)
      let tr_offset : Int := index * 8 + 28
      if (← Is_Segment_Limit_Violation (← get).TR tr_offset[0 +: 64] 8) then
        let mut tss_error_code : Selector_Error_Code ← Get_Error_Code_From_Selector (← get).TR.selector
        tss_error_code := Selector_Error_Code.setEXT tss_error_code tss_limit_ext
        liftM (Report_Invalid_TSS tss_error_code)
      new_rsp := (← Logical_Mem_Read (← get).TR tr_offset[0 +: 64] 64 Memory_Access_Type.Memory_Read Memory_Alignment_Type.Normal_Alignment false)

      if (decide (Unsigned (← Segment_Descriptor.DPL.partial new_cs.descriptor) < (← get).CPL)) then
        new_ss := (← Null_Segment (← get).SS)
        new_ss := { new_ss with selector := Segment_Selector.setRPL new_ss.selector (← Segment_Descriptor.DPL.partial new_cs.descriptor) }
    else
      if is_stack_switch then
        let (new_ss_1, new_rsp_1) ← Stack_Switch new_cs tss_limit_ext
        new_ss := new_ss_1
        new_rsp := new_rsp_1
        Default_Error_Code.assign (← Get_Error_Code_From_Selector new_ss.selector)

    if ((← get).IA32_EFER.LMA == 0b1) then
      new_rsp := (assignSlice new_rsp 0 4 (0b0000 : Bits 4))

    let target_segment_size : Int ← Get_System_Segment_Size interrupt_gate

    Default_Error_Code.setEXT (← Bit (event_type == Vectored_Event_Type.External_Interrupt or event_type == Vectored_Event_Type.Non_Maskable_Interrupt or event_type == Vectored_Event_Type.Privileged_Software_Exception_INT1))

    sizedSave event_type interrupt_gate new_ss new_rsp flags_to_save return_ip
      push_error_code error_code target_offset is_stack_switch target_segment_size

omit inst in
theorem user_ss (s : BusCpu) (v : Fin 32) (d : Payload) :
    {vectorEnd s v d with SS := nullDataSegment s.SS} = vectorEnd s v d := rfl

theorem switch_user (hc : RunNmi.Access inst s) (h : Tables s)
    (back : UserRun.TrapBacked s.external.ram) (more : Installed s.external.ram)
    (commit : s.Committed_To_Task_Switch = false) (priv : s.CPL = 3)
    (stack : s.SS.is_stack = some true) (valid : s.SS.descriptor_valid = some true)
    (ev : Synchronous event) (gate : Segment) (debug : Bool)
    (ist : (Segment_Descriptor.IST.partial gate.descriptor : Walk.Action (BitVec 3)).run
      (afterGates s) = (.ok (if debug then 1 else 0),afterGates s))
    (size : ∀ {t : BusCpu}, RunNmi.Access inst t →
      (Get_System_Segment_Size gate).run t = (.ok (64 : Int),t))
    (flags ip : Addr) (push : Bool) (code : BitVec 32) (v : Fin 32) :
    (switchStack event gate flags ip push code (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v)).run (afterGates s) =
      (.ok (),vectorEnd s v (image s debug flags ip push code)) := by
  let b := afterGates s
  let z := dataAccess b "load"
  have hb : RunNmi.Access inst b := hc.same rfl rfl
  have hz : RunNmi.Access inst z := hb.same rfl rfl
  have tb : Tables b := h.transfer_eq rfl rfl
  obtain ⟨null,test⟩ := selector_check b.SS
  have val : (Runtime.readInitialized b.SS.descriptor_valid : Walk.Action Bool).run b =
      (.ok true,b) := by rw [show b.SS.descriptor_valid = some true from valid]; rfl
  have ctrl := user_control hb.machine priv
  have dpl (t : BusCpu) :
      (Segment_Descriptor.DPL.partial kcs.descriptor : Walk.Action (BitVec 2)).run t =
        (.ok 0,t) := rfl
  have ns : (nullDataSegment s.SS).is_stack = some true := stack
  unfold switchStack
  spec_bind_with (get_run b)
  spec_bind_with (liftM_run_of_ok test b)
  spec_bind_with (get_run b)
  spec_bind_with val
  rw [no_invalid]
  spec_bind_with (liftM_run_of_ok (show Is_Non_Conforming_Code_Segment kcs = .ok true from rfl) b)
  spec_bind_with (dpl b)
  spec_bind_with ctrl
  spec_bind_with (get_run b)
  spec_bind_with (get_run b)
  spec_bind_with (Nmi.rstack b)
  spec_bind_with (liftM_run_of_ok ev.limit_bit b)
  spec_bind_with ctrl
  spec_bind_with ist
  cases debug
  · obtain ⟨k,hk⟩ := selector_error b.SS
    have zero := before_access hc k
    let err := Runtime.setSlice k 0 1 (ext event)
    spec_bind_with (stack_switch hb.machine priv tb (rsp0 hb tb))
    spec_bind_with (liftM_run_of_ok hk z)
    spec_bind_with (reset_default s k)
    spec_bind_with (user_control zero.machine priv)
    spec_bind_with (size zero)
    spec_bind_with (liftM_run_of_ok ev.external_bit (beforeSave s k))
    spec_bind_with (set_ext_after s k (ext event))
    refine Eq.trans (sized64 (before_access hc err).machine _ _ _ _ _ _ _ _ _ _) ?_
    rw (config := {transparency := .default}) [show assignSlice (0x1240000 : Addr) 0 4 (0 : Bits 4) = (0x1240000 : Addr) by decide]
    have cont := save hc back commit (.inr priv) ev gate (nullDataSegment s.SS) ns false
      flags ip push code err v (target_low v)
    rw [user_ss] at cont
    exact cont
  · let err := Runtime.setSlice s.Default_Error_Code 0 1 (ext event)
    spec_bind_with ist
    spec_bind_with (get_run b)
    spec_bind_with (liftM_run_of_ok (tss_limit tb 0x24 (.inr rfl)) b)
    spec_bind_with (get_run b)
    spec_bind_with (ist1 hb tb more)
    spec_bind_with (dpl z)
    spec_bind_with (user_control hz.machine priv)
    spec_bind_with (get_run z)
    spec_bind_with (liftM_run_of_ok (null_stack z.SS) z)
    spec_bind_with (dpl z)
    spec_bind_with (user_control hz.machine priv)
    spec_bind_with (size hz)
    spec_bind_with (liftM_run_of_ok ev.external_bit z)
    spec_bind_with (set_ext s (ext event))
    refine Eq.trans (sized64 (before_access hc err).machine _ _ _ _ _ _ _ _ _ _) ?_
    rw [show z.SS = s.SS from rfl,
      show (nullDataSegment s.SS).selector = 0 from rfl,
      show Segment_Selector.setRPL 0 0 = 0 by decide,
      show {nullDataSegment s.SS with selector := 0} = nullDataSegment s.SS from rfl]
    rw (config := {transparency := .default}) [show assignSlice (0x1220000 : Addr) 0 4 (0 : Bits 4) = (0x1220000 : Addr) by decide]
    have cont := save hc back commit (.inr priv) ev gate (nullDataSegment s.SS) ns true
      flags ip push code err v (target_low v)
    rw [user_ss] at cont
    exact cont

end Kernel.Proofs.Direct.UserFault
