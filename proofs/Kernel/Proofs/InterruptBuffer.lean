import Kernel.Proofs.InterruptBufferOrder
import Kernel.Proofs.InterruptFrameRead

namespace Kernel.Proofs.Direct.InterruptBuffer
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Layout
open Kernel.Proofs.Direct.InterruptFrame
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [inst : Bindings] {s : BusCpu} {b : X86.State Ram}

private theorem flags (saved : Saved b s.external.ram) (hc : EntryCore inst s) :
    (Emulate_Stack_Return_Read_After_CS .IRET_Header b.CS.selector s.SS
      0x1208fe8 64 64 0x1208fd8).run (afterReads s 2) =
      (.ok (expectedNmiSavedRflags b,0x1208ff0),afterReads s 3) := by
  unfold Emulate_Stack_Return_Read_After_CS
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  exact specM_tryCatch_run _ _ (saved.pops_after hc 2).flags

private theorem header_transfer (saved : Saved b s.external.ram) (hc : EntryCore inst s) :
    (Emulate_Buffered_Stack_Return_Header_Transfer 64 s.SS 0x1208fd8
      ⟨.Return_RIP,64,0x1208fd8⟩ ⟨.Return_CS,16,0x1208fe0⟩
      ⟨.Return_Flags,64,0x1208fe8⟩).run s =
      (.ok (b.RIP,b.CS.selector,expectedNmiSavedRflags b,0x1208ff0),afterReads s 3) := by
  unfold Emulate_Buffered_Stack_Return_Header_Transfer
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (saved.pops hc).rip
  spec_bind_with (saved.pops_after hc 1).cs
  spec_bind_with (flags saved hc)
  rfl

theorem buffered_header (saved : Saved b s.external.ram) (hc : EntryCore inst s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Header 64 s.SS 0x1208fd8).run s =
      (.ok (b.RIP,b.CS.selector,expectedNmiSavedRflags b,0x1208ff0),afterReads s 3) := by
  unfold Emulate_Buffered_Stack_Return_Header
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (header_plan hc h)
  exact header_transfer saved hc

theorem header (saved : Saved b s.external.ram) (hc : EntryCore inst s) (h : Ordered inst)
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

private theorem tail_read (saved : Saved b s.external.ram) (hc : EntryCore inst s) (cs : Segment) :
    (Emulate_Buffered_Stack_Return_Tail_Read .IRET_Stack 64 s.SS 0x1208ff0 false cs).run s =
      (.ok (regRsp b,b.SS.selector,0x1209000),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Tail_Read
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (saved.pops hc).rsp
  spec_bind_with (saved.pops_after hc 1).ss
  rfl

private theorem tail_transfer (saved : Saved b s.external.ram) (hc : EntryCore inst s)
    (cs : Segment) (rip : Addr) :
    (Emulate_Buffered_Stack_Return_Target_Transfer .IRET_Stack 64 s.SS 0x1208ff0
      false cs rip).run s =
      (.ok (regRsp b,b.SS.selector,0x1209000),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Target_Transfer
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  exact specM_tryCatch_run _ _ (tail_read saved hc cs)

theorem tail_target (saved : Saved b s.external.ram) (hc : EntryCore inst s) (h : Ordered inst)
    (cs : Segment) (rip : Addr) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS 0x1208ff0 cs rip).run s =
      (.ok (regRsp b,b.SS.selector,0x1209000),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Target_Pair
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (tail_plan hc h)
  exact tail_transfer saved hc cs rip

theorem tail (saved : Saved b s.external.ram) (hc : EntryCore inst s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS 0x1208ff0 kcs b.RIP).run s =
      (.ok (regRsp b,b.SS.selector,0x1209000),afterReads s 2) :=
  tail_target saved hc h kcs b.RIP

end Kernel.Proofs.Direct.InterruptBuffer
