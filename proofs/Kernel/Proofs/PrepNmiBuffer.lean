import Kernel.Proofs.PrepNmiStack
import Kernel.Proofs.PrepNmiFlags

namespace Kernel.Proofs.Direct.PrepNmi.Buffer
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Layout
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Ordered (inst : Bindings) : Prop :=
  inst.stackReturn (σ := Ram) = .fixed false false

theorem ordered {e : PlatformEnv} (he : EnvValid c6iMetalLayout e)
    (hw : GrubBoot.Hardware) (pci : GrubBoot.Pci) (k : Nat) :
    Ordered (GrubBoot.bindings e hw pci k) :=
  he.1.2.2.2.2.2.2.2.2.1 (σ := Ram)

variable {s b : Cpu} {early : Bool}

private def Test (s : Cpu) (p : Action Bool) : Prop :=
  ∃ val, p.run s = (.ok val,s)

private theorem test_bind {p : Action Bool} {k : Bool → Action Bool}
    (hp : Test s p) (hk : ∀ b, Test s (k b)) : Test s (p >>= k) := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨v,hv⟩ := hk b
  exact ⟨v,(specM_bind_run _ _ hb).trans hv⟩

private theorem test_and {p q : Action Bool} (hp : Test s p) (hq : Test s q) :
    Test s (do if (← p) then q else pure false) := by
  apply test_bind hp
  intro b
  cases b
  · exact ⟨false,rfl⟩
  · exact hq

variable [inst : Bindings] [mm : MemoryModel Ram] [dm : DataModel Ram]

private theorem eligible (hc : StackReady early s) {a : Addr} {slots : Int}
    (layout : (a = (slot early 0) ∧ slots = 3) ∨ (a = (slot early 24) ∧ slots = 2)) :
    Test s (Emulate_Stack_Return_Order_Eligible s.SS a 64 slots) := by
  obtain ⟨lam,hlam⟩ := hc.env.features s CPUID_LAM_Encoding
  obtain ⟨lass,hlass⟩ := hc.env.features s CPUID_LASS_Encoding
  have rl : CPUID_LAM.run s = (.ok lam,s) := readCPUIDFeature_run hlam
  have rs : CPUID_LASS.run s = (.ok lass,s) := readCPUIDFeature_run hlass
  have init : (Is_64Bit_Code_Segment s.CS).run s = (.ok true,s) := by
    rw [hc.cs]
    exact kcs_mode s hc.lma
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
    rcases layout with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases early <;> cases b <;> exact ⟨_,rfl⟩

theorem header_plan (hc : StackReady early s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Header_Plan 64 s.SS (slot early 0)).run s =
      (.ok (false,⟨.Return_RIP,64,(slot early 0)⟩,
        ⟨.Return_CS,16,(slot early 8)⟩,⟨.Return_Flags,64,(slot early 16)⟩),s) := by
  obtain ⟨eligible',test⟩ := eligible hc (a := (slot early 0)) (slots := 3) (.inl ⟨rfl,rfl⟩)
  unfold Ordered at h
  unfold Emulate_Buffered_Stack_Return_Header_Plan
  rw [h]
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  iterate 5 spec_bind_rfl
  spec_bind_with test
  cases early <;> cases eligible' <;> rfl

theorem tail_plan (hc : StackReady early s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Pair_Plan .IRET_Stack 64 s.SS (slot early 24)).run s =
      (.ok false,s) := by
  obtain ⟨eligible',test⟩ := eligible hc (a := (slot early 24)) (slots := 2) (.inr ⟨rfl,rfl⟩)
  unfold Ordered at h
  unfold Emulate_Buffered_Stack_Return_Pair_Plan
  rw [h]
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with test
  cases early <;> cases eligible' <;> rfl

private theorem flags (saved : Saved early b s.external) (hc : StackReady early s) :
    (Emulate_Stack_Return_Read_After_CS .IRET_Header b.CS.selector s.SS
      (slot early 16) 64 64 (slot early 0)).run (afterReads s 2) =
      (.ok (expectedNmiSavedRflags b,(slot early 24)),afterReads s 3) := by
  unfold Emulate_Stack_Return_Read_After_CS
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  cases early <;> exact specM_tryCatch_run _ _ (saved.pops_after hc 2).flags

private theorem header_transfer (saved : Saved early b s.external) (hc : StackReady early s) :
    (Emulate_Buffered_Stack_Return_Header_Transfer 64 s.SS (slot early 0)
      ⟨.Return_RIP,64,(slot early 0)⟩ ⟨.Return_CS,16,(slot early 8)⟩
      ⟨.Return_Flags,64,(slot early 16)⟩).run s =
      (.ok (b.RIP,b.CS.selector,expectedNmiSavedRflags b,(slot early 24)),afterReads s 3) := by
  unfold Emulate_Buffered_Stack_Return_Header_Transfer
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  cases early <;> (
    spec_bind_with (saved.pops hc).rip
    spec_bind_with (saved.pops_after hc 1).cs
    spec_bind_with (flags saved hc)
    rfl)

theorem buffered_header (saved : Saved early b s.external) (hc : StackReady early s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Header 64 s.SS (slot early 0)).run s =
      (.ok (b.RIP,b.CS.selector,expectedNmiSavedRflags b,(slot early 24)),afterReads s 3) := by
  unfold Emulate_Buffered_Stack_Return_Header
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (header_plan hc h)
  exact header_transfer saved hc

theorem header (saved : Saved early b s.external) (hc : StackReady early s) (h : Ordered inst)
    (sp : regRsp s = (slot early 0)) :
    (Iret_Pop_RIP_CS_Flags 64).run s =
      (.ok (b.RIP,b.CS.selector,expectedNmiSavedRflags b,(slot early 24)),afterReads s 3) := by
  have rsp : RSP.run s = (.ok ((slot early 0) : Addr),s) := by rw [← sp]; rfl
  unfold Iret_Pop_RIP_CS_Flags
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_rfl
  spec_bind_with rsp
  spec_bind_with (buffered_header saved hc h)
  spec_bind_rfl
  spec_bind_with (zeroExtend_full_run _ _)
  rw [assignSlice_bits_self]
  rfl

private theorem tail_read (saved : Saved early b s.external) (hc : StackReady early s) (cs : Segment) :
    (Emulate_Buffered_Stack_Return_Tail_Read .IRET_Stack 64 s.SS (slot early 24) false cs).run s =
      (.ok (regRsp b,b.SS.selector,(slot early 40)),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Tail_Read
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  cases early <;> (
    spec_bind_with (saved.pops hc).rsp
    spec_bind_with (saved.pops_after hc 1).ss
    rfl)

private theorem tail_transfer (saved : Saved early b s.external) (hc : StackReady early s)
    (cs : Segment) (rip : Addr) :
    (Emulate_Buffered_Stack_Return_Target_Transfer .IRET_Stack 64 s.SS (slot early 24)
      false cs rip).run s =
      (.ok (regRsp b,b.SS.selector,(slot early 40)),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Target_Transfer
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  exact specM_tryCatch_run _ _ (tail_read saved hc cs)

theorem tail_target (saved : Saved early b s.external) (hc : StackReady early s) (h : Ordered inst)
    (cs : Segment) (rip : Addr) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS (slot early 24) cs rip).run s =
      (.ok (regRsp b,b.SS.selector,(slot early 40)),afterReads s 2) := by
  unfold Emulate_Buffered_Stack_Return_Target_Pair
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with (tail_plan hc h)
  exact tail_transfer saved hc cs rip

theorem tail (saved : Saved early b s.external) (hc : StackReady early s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS (slot early 24) kcs b.RIP).run s =
      (.ok (regRsp b,b.SS.selector,(slot early 40)),afterReads s 2) :=
  tail_target saved hc h kcs b.RIP

end Kernel.Proofs.Direct.PrepNmi.Buffer
