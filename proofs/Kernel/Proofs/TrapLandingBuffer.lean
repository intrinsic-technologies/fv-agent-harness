import Kernel.Proofs.RunNmiBuffer

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule InterruptFrame
open InterruptBuffer (Ordered)
open RunNmi.Buffer (logical pop_of_logical loadCore)
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

structure KernelFrame (sp fl : Addr) (m : Ram) : Prop where
  rip : WordAt m 0x121ffd8 0x207070
  cs : WordAt m 0x121ffe0 8
  flags : WordAt m 0x121ffe8 fl
  rsp : WordAt m 0x121fff0 sp
  ss : WordAt m 0x121fff8 16

variable {s t : BusCpu} {sp fl : Addr}

private def Test (s : BusCpu) (p : Walk.Action Bool) : Prop :=
  ∃ val, p.run s = (.ok val,s)

private theorem test_bind {p : Walk.Action Bool} {k : Bool → Walk.Action Bool}
    (hp : Test s p) (hk : ∀ b, Test s (k b)) : Test s (p >>= k) := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨v,hv⟩ := hk b
  exact ⟨v,(specM_bind_run _ _ hb).trans hv⟩

private theorem test_and {p q : Walk.Action Bool} (hp : Test s p) (hq : Test s q) :
    Test s (do if (← p) then q else pure false) := by
  apply test_bind hp
  intro b
  cases b
  · exact ⟨false,rfl⟩
  · exact hq

variable [inst : Bindings]

private theorem eligible (hc : SlotCore inst s) {a : Addr} {slots : Int}
    (layout : (a = 0x121ffd8 ∧ slots = 3) ∨ (a = 0x121fff0 ∧ slots = 2)) :
    Test s (Emulate_Stack_Return_Order_Eligible s.SS a 64 slots) := by
  obtain ⟨lam,hlam⟩ := hc.machine.env.features s CPUID_LAM_Encoding
  obtain ⟨lass,hlass⟩ := hc.machine.env.features s CPUID_LASS_Encoding
  have rl : CPUID_LAM.run s = (.ok lam,s) := readCPUIDFeature_run hlam
  have rs : CPUID_LASS.run s = (.ok lass,s) := readCPUIDFeature_run hlass
  have init : (Is_64Bit_Code_Segment s.CS).run s = (.ok true,s) := by
    exact hc.cs.1 s hc.machine.lma
  have size : (slots == 2 || slots == 3) = true := by
    rcases layout with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  unfold Emulate_Stack_Return_Order_Eligible
  simp only [size,beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind,hc.stack]
  apply test_bind
  · repeat apply test_and
    all_goals first
      | exact ⟨_,rfl⟩
      | exact ⟨_,(specM_bind_run _ _ rl).trans rfl⟩
      | exact ⟨_,(specM_bind_run _ _ rs).trans rfl⟩
      | exact ⟨true,init⟩
  · intro b
    rcases layout with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases b <;> exact ⟨_,rfl⟩

theorem header_plan (hc : SlotCore inst s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Header_Plan 64 s.SS 0x121ffd8).run s =
      (.ok (false,⟨.Return_RIP,64,0x121ffd8⟩,
        ⟨.Return_CS,16,0x121ffe0⟩,⟨.Return_Flags,64,0x121ffe8⟩),s) := by
  obtain ⟨eligible',test⟩ := eligible hc (a := 0x121ffd8) (slots := 3) (.inl ⟨rfl,rfl⟩)
  unfold Ordered at h
  unfold Emulate_Buffered_Stack_Return_Header_Plan
  rw [h]
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  iterate 5 spec_bind_rfl
  spec_bind_with test
  cases eligible' <;> rfl

theorem tail_plan (hc : SlotCore inst s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Pair_Plan .IRET_Stack 64 s.SS 0x121fff0).run s =
      (.ok false,s) := by
  obtain ⟨eligible',test⟩ := eligible hc (a := 0x121fff0) (slots := 2) (.inr ⟨rfl,rfl⟩)
  unfold Ordered at h
  unfold Emulate_Buffered_Stack_Return_Pair_Plan
  rw [h]
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with test
  cases eligible' <;> rfl

structure DebugPops (sp fl : Addr) (s : BusCpu) : Prop where
  rip : Pop s 0x121ffd8 0x207070#64
  cs : Pop s 0x121ffe0 8#16
  flags : Pop s 0x121ffe8 fl
  rsp : Pop s 0x121fff0 sp
  ss : Pop s 0x121fff8 16#16

theorem pops (h : KernelFrame sp fl s.external.ram) (hc : SlotCore inst s) :
    DebugPops sp fl s :=
  ⟨pop_of_logical hc (by decide) (logical hc h.rip (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc (InterruptFrame.selector (v := 8) h.cs)
     (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc h.flags (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc h.rsp (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc (InterruptFrame.selector (v := 16) h.ss)
     (by decide) (by decide))⟩

theorem popsAfter (h : KernelFrame sp fl s.external.ram) (hc : SlotCore inst s) (k : Nat) :
    DebugPops sp fl (afterReads s k) := by
  have hh : SlotCore inst (afterReads s k) ∧ KernelFrame sp fl (afterReads s k).external.ram := by
    induction k with
    | zero => exact ⟨hc,h⟩
    | succ k ih => exact ⟨loadCore ih.1,ih.2⟩
  exact pops hh.2 hh.1

private theorem flags (saved : KernelFrame sp fl s.external.ram) (hc : SlotCore inst s) :
    (Emulate_Stack_Return_Read_After_CS .IRET_Header 8#16 s.SS
      0x121ffe8 64 64 0x121ffd8).run (afterReads s 2) =
      (.ok (fl,0x121fff0),afterReads s 3) := by
  unfold Emulate_Stack_Return_Read_After_CS
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  exact specM_tryCatch_run _ _ (popsAfter saved hc 2).flags

private theorem header_transfer (saved : KernelFrame sp fl s.external.ram) (hc : SlotCore inst s) :
    (Emulate_Buffered_Stack_Return_Header_Transfer 64 s.SS 0x121ffd8
      ⟨.Return_RIP,64,0x121ffd8⟩ ⟨.Return_CS,16,0x121ffe0⟩
      ⟨.Return_Flags,64,0x121ffe8⟩).run s =
      (.ok (0x207070,8#16,fl,0x121fff0),afterReads s 3) := by
  unfold Emulate_Buffered_Stack_Return_Header_Transfer
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (pops saved hc).rip
  spec_bind_with (popsAfter saved hc 1).cs
  spec_bind_with (flags saved hc)
  rfl

theorem buffered_header (saved : KernelFrame sp fl s.external.ram) (hc : SlotCore inst s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Header 64 s.SS 0x121ffd8).run s =
      (.ok (0x207070,8#16,fl,0x121fff0),afterReads s 3) := by
  unfold Emulate_Buffered_Stack_Return_Header
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (header_plan hc h)
  exact header_transfer saved hc

theorem header (saved : KernelFrame sp fl s.external.ram) (hc : SlotCore inst s) (h : Ordered inst)
    (rspEq : regRsp s = 0x121ffd8) :
    (Iret_Pop_RIP_CS_Flags 64).run s =
      (.ok (0x207070,8#16,fl,0x121fff0),afterReads s 3) := by
  have rsp : RSP.run s = (.ok (0x121ffd8 : Addr),s) := by rw [← rspEq]; rfl
  unfold Iret_Pop_RIP_CS_Flags
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_rfl
  spec_bind_with rsp
  spec_bind_with (buffered_header saved hc h)
  spec_bind_rfl
  spec_bind_with (zeroExtend_full_run _ _)
  rw [assignSlice_bits_self]
  rfl

private theorem tail_read (saved : KernelFrame sp fl s.external.ram) (hc : SlotCore inst s) (cs : Segment) :
    (Emulate_Buffered_Stack_Return_Tail_Read .IRET_Stack 64 s.SS 0x121fff0 false cs).run s =
      (.ok (sp,16#16,0x1220000),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Tail_Read
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (pops saved hc).rsp
  spec_bind_with (popsAfter saved hc 1).ss
  rfl

private theorem tail_transfer (saved : KernelFrame sp fl s.external.ram) (hc : SlotCore inst s)
    (cs : Segment) (rip : Addr) :
    (Emulate_Buffered_Stack_Return_Target_Transfer .IRET_Stack 64 s.SS 0x121fff0
      false cs rip).run s =
      (.ok (sp,16#16,0x1220000),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Target_Transfer
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  exact specM_tryCatch_run _ _ (tail_read saved hc cs)

theorem tail_target (saved : KernelFrame sp fl s.external.ram) (hc : SlotCore inst s) (h : Ordered inst)
    (cs : Segment) (rip : Addr) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS 0x121fff0 cs rip).run s =
      (.ok (sp,16#16,0x1220000),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Target_Pair
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (tail_plan hc h)
  exact tail_transfer saved hc cs rip

variable [Kernel.Proofs.NetworkConfig]

theorem iret (h : IRQ.Armed s) (code : Immutable s.external.ram)
    (pc : s.RIP = 0x207221)
    (run : (Instructions.Operations.IRET 64).run (Nmi.prepareReturn s) = (.ok (),t))
    (branch : t.Branch_Taken = true) (clear : t.Repeat_String_Operation = false)
    (mode : In64BitMode t) : X86.Machine.step s = some (.next t) := by
  have enc : Encoded s.RIP [0x48,0xcf] := pc.symm ▸ (show Encoded 0x207221 [0x48,0xcf] by decide +kernel)
  have c := enc.bytes (s := s) code
  have hf := MemoryModel.modelReady_fetchReady (s := s) h.model
  have pre : BytesAt (beforeFetch s) (beforeFetch s).RIP [0x48,0xcf] := c
  have f : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok 0xcf,afterFetches (beforeFetch s) 3) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf pre enc.low 1 (by decide) (by decide)
  have md : In64BitMode (afterFetches (beforeFetch s) 3) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have dec := Nmi.dispatch _ (rexContext s.DS 0x48) rfl f md
  rw [Nmi.select _ _ md] at dec
  have done := dec.trans (congrArg some run)
  have step := IRQ.Library.X86Proofs.step_rex_legacy0 s t h 0x48 0xcf []
    (by unfold RexPrefix; decide) (legacyOpcode_of_check _ ⟨by decide,by decide⟩)
    c enc.low done mode
  have done' : finishStep t = t := by
    unfold finishStep
    rw [ite_eq_right (by simp [branch])]
  rw [finishDecoded_of_clear _ t clear,done'] at step
  exact step

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
