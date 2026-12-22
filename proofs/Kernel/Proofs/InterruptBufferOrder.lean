import Kernel.Proofs.Fetch

namespace Kernel.Proofs.Direct.InterruptBuffer
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Layout
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Ordered (inst : Bindings) : Prop :=
  inst.stackReturn (σ := Uart.Bus) = .fixed false false

theorem ordered {e : PlatformEnv} (he : EnvValid c6iMetalLayout e) (tick : BitVec 64) :
    Ordered (mkStepBindings e.staticBindings tick) :=
  he.1.2.2.2.2.2.2.2.2.1 (σ := Uart.Bus)

variable {s : BusCpu}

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

private theorem eligible (hc : EntryCore inst s) {a : Addr} {slots : Int}
    (layout : (a = 0x1208fd8 ∧ slots = 3) ∨ (a = 0x1208ff0 ∧ slots = 2)) :
    Test s (Emulate_Stack_Return_Order_Eligible s.SS a 64 slots) := by
  obtain ⟨lam,hlam⟩ := hc.machine.env.features s CPUID_LAM_Encoding
  obtain ⟨lass,hlass⟩ := hc.machine.env.features s CPUID_LASS_Encoding
  have rl : CPUID_LAM.run s = (.ok lam,s) := readCPUIDFeature_run hlam
  have rs : CPUID_LASS.run s = (.ok lass,s) := readCPUIDFeature_run hlass
  have init : (Is_64Bit_Code_Segment s.CS).run s = (.ok true,s) := by
    rw [hc.cs]
    exact kcs_mode s hc.machine.lma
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

theorem header_plan (hc : EntryCore inst s) (h : Ordered inst) :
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

theorem tail_plan (hc : EntryCore inst s) (h : Ordered inst) :
    (Emulate_Buffered_Stack_Return_Pair_Plan .IRET_Stack 64 s.SS 0x1208ff0).run s =
      (.ok false,s) := by
  obtain ⟨eligible',test⟩ := eligible hc (a := 0x1208ff0) (slots := 2) (.inr ⟨rfl,rfl⟩)
  unfold Ordered at h
  unfold Emulate_Buffered_Stack_Return_Pair_Plan
  rw [h]
  simp only [beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with test
  cases eligible' <;> rfl

end Kernel.Proofs.Direct.InterruptBuffer
