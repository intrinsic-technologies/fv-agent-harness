import Kernel.Proofs.ScheduleRunModel
import Kernel.Proofs.InterruptBuffer
import Kernel.Proofs.NmiDecode

namespace Kernel.Proofs.Direct.RunNmi.Buffer
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions InterruptFrame Schedule
open InterruptBuffer (Ordered)
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {s t : BusCpu} {b : X86.State Ram} {a : Addr}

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
    (layout : (a = 0x1208fd8 ∧ slots = 3) ∨ (a = 0x1208ff0 ∧ slots = 2)) :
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
    (Emulate_Buffered_Stack_Return_Header_Plan 64 s.SS 0x1208fd8).run s =
      (.ok (false,⟨.Return_RIP,64,0x1208fd8⟩,
        ⟨.Return_CS,16,0x1208fe0⟩,⟨.Return_Flags,64,0x1208fe8⟩),s) := by
  obtain ⟨eligible',test⟩ := eligible hc (a := 0x1208fd8) (slots := 3) (.inl ⟨rfl,rfl⟩)
  unfold Ordered at h
  unfold Emulate_Buffered_Stack_Return_Header_Plan
  rw [h]
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  iterate 5 spec_bind_rfl
  spec_bind_with test
  cases eligible' <;> rfl

theorem tail_plan (hc : SlotCore inst s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Pair_Plan .IRET_Stack 64 s.SS 0x1208ff0).run s =
      (.ok false,s) := by
  obtain ⟨eligible',test⟩ := eligible hc (a := 0x1208ff0) (slots := 2) (.inr ⟨rfl,rfl⟩)
  unfold Ordered at h
  unfold Emulate_Buffered_Stack_Return_Pair_Plan
  rw [h]
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with test
  cases eligible' <;> rfl

theorem logical {n : Nat} {v : BitVec n} (hc : SlotCore inst s)
    (h : BusMemory.ValueAt s.external.ram a v) (width : n = 16 ∨ n = 64)
    (low : 0x100000 ≤ a.toNat ∧ a.toNat + n / 8 ≤ 2^30) : Logical s a v := by
  have seg := SegAccess.nullData s.SS (hc.seg true).1 (hc.seg true).2 a
  have ready : DataReadable s a (n / 8) := ⟨low.2,low.1,h.present⟩
  have read := logicalMemRead_run_seg s hc _ a a seg n (by omega)
    .Memory_Read (.inl rfl) ready.low ready.mem
  unfold Logical
  rw [read]
  change (Except.ok (memLoad s.external a n), dataAccess s "load") = _
  rw [h.load (by omega) low.2]

theorem pop_of_logical {n : Nat} {v : BitVec n} (hc : SlotCore inst s)
    (width : n = 16 ∨ n = 64) (read : Logical s a v) : Pop s a v := by
  have mode := in64BitMode_of_flatCode64 hc.cs
    hc.machine.lma
  have legal : ((n : Int) == 16 || (n : Int) == 32 || (n : Int) == 64) = true := by
    rcases width with rfl | rfl <;> decide
  unfold Pop Pop_Stack
  simp only [show (0 : Int) ≤ n by omega,decide_true,legal,beq_self_eq_true,Bool.or_true,
    assert_of_true,pure_bind,hc.stack]
  refine (specM_bind_run _ _ (s := s) (t := s) (value := true) rfl).trans ?_
  refine (specM_bind_run _ _ (s := s) (t := s) (value := ()) rfl).trans ?_
  refine (specM_bind_run _ _ (stackAddressSize_run_of_stack s _ hc.stack mode)).trans ?_
  refine (specM_bind_run (Std.Integer.Positive_Divide 64 8 :
    X86.Runtime.SpecM X86.Exception BusCpu Int) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ mode).trans ?_
  refine (specM_bind_run (liftM (Null_Segment s.SS)) _ (s := s) (t := s)
    (value := nullDataSegment s.SS) rfl).trans ?_
  refine (specM_bind_run (X86.Runtime.requireSliceLow a 0 64) _ (s := s) (t := s)
    (value := a) (requireSliceLow_full_run s a)).trans ?_
  refine (specM_bind_run (Std.Bits.Zero_Extend (source_size := 64) a 64) _ (s := s) (t := s)
    (value := a) (zeroExtend_full_run s a)).trans ?_
  refine (specM_bind_run _ _ read).trans ?_
  refine (specM_bind_run _ _ (s := dataAccess s "load") (t := dataAccess s "load")
    (value := (a + 8 : BitVec 64)) rfl).trans ?_
  simp only [show ((64 : Int) == 16) = false from rfl,Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run _ _ (requireSliceLow_full_run _ _)).trans ?_
  exact (specM_bind_run _ _ (zeroExtend_full_run _ _)).trans rfl

theorem pops (h : Saved b s.external.ram) (hc : SlotCore inst s) : Pops b s :=
  ⟨pop_of_logical hc (by decide) (logical hc h.rip (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc (InterruptFrame.selector h.cs) (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc h.flags (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc h.rsp (by decide) (by decide)),
   pop_of_logical hc (by decide) (logical hc (InterruptFrame.selector h.ss) (by decide) (by decide))⟩

theorem loadCore (h : SlotCore inst s) : SlotCore inst (dataAccess s "load") :=
  h.transfer_eq rfl rfl

theorem popsAfter (h : Saved b s.external.ram) (hc : SlotCore inst s) (k : Nat) :
    Pops b (afterReads s k) := by
  have hh : SlotCore inst (afterReads s k) ∧ Saved b (afterReads s k).external.ram := by
    induction k with
    | zero => exact ⟨hc,h⟩
    | succ k ih => exact ⟨loadCore ih.1,ih.2⟩
  exact pops hh.2 hh.1

private theorem flags (saved : Saved b s.external.ram) (hc : SlotCore inst s) :
    (Emulate_Stack_Return_Read_After_CS .IRET_Header b.CS.selector s.SS
      0x1208fe8 64 64 0x1208fd8).run (afterReads s 2) =
      (.ok (expectedNmiSavedRflags b,0x1208ff0),afterReads s 3) := by
  unfold Emulate_Stack_Return_Read_After_CS
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  exact specM_tryCatch_run _ _ (popsAfter saved hc 2).flags

private theorem header_transfer (saved : Saved b s.external.ram) (hc : SlotCore inst s) :
    (Emulate_Buffered_Stack_Return_Header_Transfer 64 s.SS 0x1208fd8
      ⟨.Return_RIP,64,0x1208fd8⟩ ⟨.Return_CS,16,0x1208fe0⟩
      ⟨.Return_Flags,64,0x1208fe8⟩).run s =
      (.ok (b.RIP,b.CS.selector,expectedNmiSavedRflags b,0x1208ff0),afterReads s 3) := by
  unfold Emulate_Buffered_Stack_Return_Header_Transfer
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (pops saved hc).rip
  spec_bind_with (popsAfter saved hc 1).cs
  spec_bind_with (flags saved hc)
  rfl

theorem buffered_header (saved : Saved b s.external.ram) (hc : SlotCore inst s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Header 64 s.SS 0x1208fd8).run s =
      (.ok (b.RIP,b.CS.selector,expectedNmiSavedRflags b,0x1208ff0),afterReads s 3) := by
  unfold Emulate_Buffered_Stack_Return_Header
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (header_plan hc h)
  exact header_transfer saved hc

theorem header (saved : Saved b s.external.ram) (hc : SlotCore inst s) (h : Ordered inst)
    (sp : regRsp s = 0x1208fd8) :
    (Iret_Pop_RIP_CS_Flags 64).run s =
      (.ok (b.RIP,b.CS.selector,expectedNmiSavedRflags b,0x1208ff0),afterReads s 3) := by
  have rsp : RSP.run s = (.ok (0x1208fd8 : Addr),s) := by rw [← sp]; rfl
  unfold Iret_Pop_RIP_CS_Flags
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_rfl
  spec_bind_with rsp
  spec_bind_with (buffered_header saved hc h)
  spec_bind_rfl
  spec_bind_with (zeroExtend_full_run _ _)
  rw [assignSlice_bits_self]
  rfl

private theorem tail_read (saved : Saved b s.external.ram) (hc : SlotCore inst s) (cs : Segment) :
    (Emulate_Buffered_Stack_Return_Tail_Read .IRET_Stack 64 s.SS 0x1208ff0 false cs).run s =
      (.ok (regRsp b,b.SS.selector,0x1209000),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Tail_Read
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (pops saved hc).rsp
  spec_bind_with (popsAfter saved hc 1).ss
  rfl

private theorem tail_transfer (saved : Saved b s.external.ram) (hc : SlotCore inst s)
    (cs : Segment) (rip : Addr) :
    (Emulate_Buffered_Stack_Return_Target_Transfer .IRET_Stack 64 s.SS 0x1208ff0
      false cs rip).run s =
      (.ok (regRsp b,b.SS.selector,0x1209000),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Target_Transfer
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  exact specM_tryCatch_run _ _ (tail_read saved hc cs)

theorem tail_target (saved : Saved b s.external.ram) (hc : SlotCore inst s) (h : Ordered inst)
    (cs : Segment) (rip : Addr) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS 0x1208ff0 cs rip).run s =
      (.ok (regRsp b,b.SS.selector,0x1209000),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Target_Pair
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (tail_plan hc h)
  exact tail_transfer saved hc cs rip

variable [Kernel.Proofs.NetworkConfig]

theorem iret (h : IRQ.Armed s) (code : Immutable s.external.ram)
    (pc : s.RIP = 0x207290)
    (run : (Instructions.Operations.IRET 64).run (Nmi.prepareReturn s) = (.ok (),t))
    (branch : t.Branch_Taken = true) (clear : t.Repeat_String_Operation = false)
    (mode : In64BitMode t) : X86.Machine.step s = some (.next t) := by
  have enc : Encoded s.RIP [0x48,0xcf] := pc.symm ▸ Nmi.encoded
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

end Kernel.Proofs.Direct.RunNmi.Buffer
