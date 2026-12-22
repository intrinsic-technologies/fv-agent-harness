import Kernel.Proofs.NmiVector
import Kernel.Proofs.InterruptControl
import Kernel.Proofs.InterruptGate
import Kernel.Proofs.NmiFlags

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptGate InterruptPush

variable {s : BusCpu}

structure VectorInput (s : BusCpu) : Prop where
  extra : Context s
  fl : Flags s
  active : s.Thread_Status = .THREAD_ACTIVE
  single : s.Debug_Single_Step_Trap_Detected = false
  task : s.Debug_Task_Switch_Trap_Detected = false
  commit : s.Committed_To_Task_Switch = false

theorem no_commit (v : VectorInput s) :
    (modify ({· with Committed_To_Task_Switch := false}) : Walk.Action Unit).run s =
      (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with Committed_To_Task_Switch := false}) = _
  rw [← v.commit]

theorem extended (s : BusCpu) (x : BitVec 16) :
    (Std.Bits.Zero_Extend (source_size := 16) x 64 : Walk.Action Addr).run s =
      (.ok (BitVec.zeroExtend 64 x),s) := by
  rw [stdZeroExtend_eq_pure (n := 16) x (by decide)]; rfl

theorem ext1 (s : BusCpu) :
    (Default_Error_Code.setEXT 1).run s =
      (.ok (),{s with Default_Error_Code := Runtime.setSlice s.Default_Error_Code 0 1 1}) := rfl

theorem toStack_run (s : BusCpu) :
    (Default_Error_Code.setEXT 1).run (gateReads s) = (.ok (),toStack s) := by
  rw [toStack_eq]; exact ext1 (gateReads s)

theorem reset_code (s : BusCpu) :
    (Default_Error_Code.assign 0).run (five (image s) (toStack s)) = (.ok (),afterSave s) := by
  rw [afterSave_eq]; rfl

theorem rstack (s : BusCpu) : RSP.run s = (.ok (regRsp s),s) := rfl

variable [inst : Bindings]

theorem end_stack (hc : EntryCore inst s) (ss : s.SS = kss) (rip : Addr) :
    (Update_Stack_Pointer s.SS 0x1208fd8).run {s with RIP := rip, Branch_Taken := true} =
      (.ok (),{s with
        RIP := rip
        Branch_Taken := true
        GPR := Vector.set s.GPR (gprIndex 4) 0x1208fd8}) := by
  have hc' : EntryCore inst {s with RIP := rip, Branch_Taken := true} := hc.transfer_eq rfl rfl
  exact InterruptControl.stack hc' ss _

omit inst in
theorem linear_ss (s : BusCpu) : (afterLinear s).SS = s.SS := rfl

theorem stack_finish (hc : EntryCore inst s) (ss : s.SS = kss) :
    (Update_Stack_Pointer (afterLinear (afterLinear (afterLinear s))).SS 0x1208fd8).run
      {afterSave s with RIP := 0x207290, Branch_Taken := true} = (.ok (),vectorEnd s) := by
  rw [linear_ss, linear_ss, linear_ss]
  exact end_stack (afterSave_core hc) ss _

theorem vector_run (hc : EntryCore inst s) (v : VectorInput s) (err : BitVec 32) :
    (Handle_Vectored_Event .Non_Maskable_Interrupt 2 err s.RIP).run s =
      (.ok (),vectorEnd s) := by
  let a := afterLinear s
  let b := afterLinear (afterLinear a)
  let d := gateReads s
  let z := afterSave s
  have ta := v.extra.tables.afterLinear
  have tb := ta.afterLinear.afterLinear
  have ha : EntryCore inst a := core_afterLinear hc
  have hb : EntryCore inst b := core_afterLinear (core_afterLinear ha)
  have hd : EntryCore inst d := gateCore hc
  have ht := toStack_core hc
  have hz : EntryCore inst z := afterSave_core hc
  have sp := five_spec ht v.extra.backed (image s)
  have fl : Flags z := v.fl.of_eq rfl
  have dg : Clear_Debug_Single_Step_Traps.run z = (.ok (),z) := debug z v.single v.task
  have ist : (Segment_Descriptor.IST.partial gate.descriptor : Walk.Action (BitVec 3)).run b =
      (.ok 2,b) := rfl
  have dpl : (Segment_Descriptor.DPL.partial kcs.descriptor : Walk.Action (BitVec 2)).run z =
      (.ok 0,z) := rfl
  unfold Handle_Vectored_Event
  spec_bind_rfl
  spec_bind_with (noVMX v.extra.vmx)
  spec_bind_with (fred hc)
  spec_bind_with (runActive v.active)
  spec_bind_with (save_flags s)
  spec_bind_with (no_error hc)
  spec_bind_with (no_commit v)
  spec_bind_with (liftM_run_of_ok (show Std.Bits.Unsigned_Saturate 2 16 = .ok 2 from rfl) s)
  spec_bind_with (low hc v.extra.tables)
  spec_bind_with (liftM_run_of_ok (show Get_Segment_Type gate = .ok .System_Interrupt_Gate from rfl) a)
  spec_bind_with (InterruptControl.mode ha)
  spec_bind_with (readControl ha)
  spec_bind_rfl
  spec_bind_with (show (Segment_Descriptor.P.partial gate.descriptor : Walk.Action (BitVec 1)).run a =
    (.ok 1,a) from rfl)
  spec_bind_with (target ha ta)
  spec_bind_with (show (Segment_Descriptor.P.partial kcs.descriptor : Walk.Action (BitVec 1)).run b =
    (.ok 1,b) from rfl)
  spec_bind_with (show (Segment_Descriptor.A.partial kcs.descriptor : Walk.Action (BitVec 1)).run b =
    (.ok 1,b) from rfl)
  spec_bind_with (get_run b)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector b.SS.selector = .ok false by
    rw [show b.SS = kss from v.extra.ss]; rfl) b)
  spec_bind_with (get_run b)
  spec_bind_with (show (Runtime.readInitialized b.SS.descriptor_valid : Walk.Action Bool).run b =
    (.ok true,b) by rw [show b.SS = kss from v.extra.ss]; rfl)
  spec_bind_with (liftM_run_of_ok (show Is_Non_Conforming_Code_Segment kcs = .ok true from rfl) b)
  spec_bind_with (show (Segment_Descriptor.DPL.partial kcs.descriptor : Walk.Action (BitVec 2)).run b =
    (.ok 0,b) from rfl)
  spec_bind_with (readControl hb)
  spec_bind_with (get_run b)
  spec_bind_with (get_run b)
  spec_bind_with (rstack b)
  spec_bind_with (liftM_run_of_ok (show Bit true = .ok 1 from rfl) b)
  spec_bind_with (readControl hb)
  spec_bind_with ist
  spec_bind_with ist
  spec_bind_with (get_run b)
  spec_bind_with (liftM_run_of_ok (limit hb tb) b)
  spec_bind_with (get_run b)
  spec_bind_with (tb.ist2 hb)
  spec_bind_with (show (Segment_Descriptor.DPL.partial kcs.descriptor : Walk.Action (BitVec 2)).run d =
    (.ok 0,d) from rfl)
  spec_bind_with (readControl hd)
  spec_bind_with (readControl hd)
  spec_bind_with (size hd)
  spec_bind_with (liftM_run_of_ok (show Bit true = .ok 1 from rfl) d)
  spec_bind_with (toStack_run s)
  spec_bind_with (InterruptControl.mode ht)
  spec_bind_with (get_run (toStack s))
  spec_bind_with (extended (toStack s) s.SS.selector)
  spec_bind_with sp.ss
  spec_bind_with (rstack (afterSS (image s) (toStack s)))
  spec_bind_with sp.rsp
  spec_bind_with sp.flags
  spec_bind_with (get_run (afterFlags (image s) (toStack s)))
  spec_bind_with (extended (afterFlags (image s) (toStack s)) s.CS.selector)
  spec_bind_with sp.cs
  spec_bind_with sp.rip
  spec_bind_rfl
  spec_bind_with (reset_code s)
  spec_bind_with (InterruptControl.check (rip := 0x207290) hz ⟨by decide,by decide⟩)
  spec_bind_with (InterruptControl.mode hz)
  spec_bind_with (readControl hz)
  spec_bind_with (shadow hz)
  spec_bind_with (readControl hz)
  spec_bind_with dpl
  spec_bind_with (shadow hz)
  spec_bind_with dpl
  spec_bind_with (endbranch hz)
  spec_bind_with dg
  spec_bind_with fl.clearTF
  spec_bind_with (InterruptControl.mode hz)
  spec_bind_with fl.clearIF
  spec_bind_with fl.clearVM
  spec_bind_with fl.clearRF
  spec_bind_with fl.clearNT
  spec_bind_with (liftM_run_of_ok (show Is_Conforming_Code_Segment kcs = .ok false from rfl) z)
  spec_bind_with (InterruptControl.branch hz 0x207290)
  exact stack_finish hc v.extra.ss

end Kernel.Proofs.Direct.Nmi
