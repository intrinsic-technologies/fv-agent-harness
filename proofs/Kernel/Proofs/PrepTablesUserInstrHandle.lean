import Kernel.Proofs.PrepTablesUserInstrDescriptor

namespace Kernel.Proofs.Direct.UserInstr.Selector
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {seg : Segment} {sel : Segment_Selector} {v : Addr} {s : BusCpu}

private theorem system (seg : Segment) (sel : Segment_Selector) (v : Addr) :
    Is_System_Segment (DescriptorRead.loaded seg sel v) =
      .ok ((v.extractLsb' 44 1 == 0) and true) := by
  unfold Is_System_Segment Segment_Descriptor.S.partial
  simp only [DescriptorRead.loaded,readSlice_ofValue,pure_bind]
  rfl

private theorem privilege (s : BusCpu) (v : Addr) :
    (Segment_Descriptor.DPL.partial (Runtime.InitializedBits.ofValue v) : Walk.Action _).run s =
      (.ok (v.extractLsb' 45 2),s) := by
  unfold Segment_Descriptor.DPL.partial
  rw [readSlice_ofValue]
  rfl

variable [inst : Bindings]

theorem handleTask (hLma : s.IA32_EFER.LMA = 1)
    (task : Is_Task_Segment (DescriptorRead.loaded seg sel v) = .ok true)
    (initiator : Task_Switch_Initiator) (ip : Addr) :
    (Handle_Task (DescriptorRead.loaded seg sel v) initiator ip).run s =
      (.error (gp sel),s) := by
  unfold Handle_Task
  spec_bind_with (liftM_run_of_ok task s)
  spec_bind_rfl
  spec_bind_with (get_run s)
  spec_bind_with (liftM_run_of_ok (system seg sel v) s)
  spec_bind_with (privilege s v)
  spec_bind_with (get_run s)
  spec_bind_with (privilege s v)
  have yes : ∀ a b c : Bool, ((true or a) or b or c) = true := by decide
  simp only [hLma,beq_self_eq_true,yes,↓reduceIte]
  rfl

end Kernel.Proofs.Direct.UserInstr.Selector
