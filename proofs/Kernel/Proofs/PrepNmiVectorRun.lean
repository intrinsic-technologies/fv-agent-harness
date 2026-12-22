import Kernel.Proofs.PrepNmiVector

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Guarantees.Definitions
open DescriptorRead (kss)

variable {s : Cpu} {early : Bool}

structure VectorInput (early : Bool) (s : Cpu) : Prop where
  extra : Context early s
  fl : Flags s
  active : s.Thread_Status = .THREAD_ACTIVE
  single : s.Debug_Single_Step_Trap_Detected = false
  task : s.Debug_Task_Switch_Trap_Detected = false
  commit : s.Committed_To_Task_Switch = false

theorem no_commit (v : VectorInput early s) :
    (modify ({· with Committed_To_Task_Switch := false}) : Action Unit).run s =
      (.ok (),s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (),
    {s with Committed_To_Task_Switch := false}) = _
  rw [← v.commit]

theorem extended (s : Cpu) (x : BitVec 16) :
    (Std.Bits.Zero_Extend (source_size := 16) x 64 : Action Addr).run s =
      (.ok (BitVec.zeroExtend 64 x),s) := by
  rw [stdZeroExtend_eq_pure (n := 16) x (by decide)]; rfl

theorem ext1 (s : Cpu) :
    (Default_Error_Code.setEXT 1).run s =
      (.ok (),{s with Default_Error_Code := Runtime.setSlice s.Default_Error_Code 0 1 1}) := rfl

theorem toStack_run (early : Bool) (s : Cpu) :
    (Default_Error_Code.setEXT 1).run (gateReads early s) = (.ok (),toStack early s) := by
  rw [toStack_eq]; exact ext1 (gateReads early s)

theorem reset_code (early : Bool) (s : Cpu) :
    (Default_Error_Code.assign 0).run (five early s (toStack early s)) = (.ok (),afterSave early s) := by
  rw [afterSave_eq]; rfl

theorem rstack (s : Cpu) : RSP.run s = (.ok (regRsp s),s) := rfl

variable [inst : Bindings]

theorem end_stack (early : Bool) (hc : PrepRam.Core inst s) (ss : s.SS = kss) (rip : Addr) :
    (Update_Stack_Pointer s.SS (slot early 0)).run {s with RIP := rip, Branch_Taken := true} =
      (.ok (),{s with
        RIP := rip
        Branch_Taken := true
        GPR := Vector.set s.GPR (gprIndex 4) (slot early 0)}) := by
  have hc' : PrepRam.Core inst {s with RIP := rip, Branch_Taken := true} := hc.transfer_eq rfl rfl
  exact stack hc' ss _

omit inst in
theorem linear_ss (s : Cpu) : (afterLinear s).SS = s.SS := rfl

theorem stack_finish (early : Bool) (hc : PrepRam.Core inst s) (ss : s.SS = kss) :
    (Update_Stack_Pointer (afterLinear (afterLinear (afterLinear s))).SS (slot early 0)).run
      {clearResumeFlag (afterSave early s) with RIP := 0x207290, Branch_Taken := true} = (.ok (),vectorEnd early s) := by
  rw [linear_ss, linear_ss, linear_ss]
  exact end_stack early (core_clean (afterSave_core early hc)) ss _

theorem vector_run (hc : PrepRam.Core inst s) (v : VectorInput early s) (err : BitVec 32) :
    (Handle_Vectored_Event .Non_Maskable_Interrupt 2 err s.RIP).run s =
      (.ok (),vectorEnd early s) := by
  let path := early
  let a := afterLinear s
  let b := afterLinear (afterLinear a)
  let d := gateReads early s
  let z := afterSave early s
  have ta := v.extra.tables.afterLinear
  have tb := ta.afterLinear.afterLinear
  have ha : PrepRam.Core inst a := core_afterLinear hc
  have hb : PrepRam.Core inst b := core_afterLinear (core_afterLinear ha)
  have hd : PrepRam.Core inst d := gateCore early hc
  have ht := toStack_core early hc
  have hz : PrepRam.Core inst z := afterSave_core early hc
  have sp := five_spec (stackReady ht early) v.extra.backed s
  let aligned := Runtime.assignSlice (if early then (0x1240000 : Addr) else 0x1209000) 0 4 (0#4)
  have aligned_slot : aligned = slot early 40 := by
    unfold aligned
    cases early <;> decide
  have pushSS : (Push_Stack b.SS aligned kcs 64 64 (BitVec.zeroExtend 64 s.SS.selector) false).run
      (toStack early s) = (.ok (slot early 32),afterSS early s (toStack early s)) := by
    rw [aligned_slot]
    exact sp.ss
  have fl : Flags z := v.fl.of_eq rfl
  have dg : Clear_Debug_Single_Step_Traps.run z = (.ok (),z) := debug z v.single v.task
  have ist : (Segment_Descriptor.IST.partial (gate early).descriptor : Action (BitVec 3)).run b =
      (.ok (if early then 0 else 2),b) := by cases early <;> rfl
  have dpl : (Segment_Descriptor.DPL.partial kcs.descriptor : Action (BitVec 2)).run z =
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
  spec_bind_with (liftM_run_of_ok (show Get_Segment_Type (gate early) = .ok .System_Interrupt_Gate by cases early <;> rfl) a)
  spec_bind_with (mode ha)
  spec_bind_with (readControl ha)
  spec_bind_rfl
  spec_bind_with (show (Segment_Descriptor.P.partial (gate early).descriptor : Action (BitVec 1)).run a =
    (.ok 1,a) by cases early <;> rfl)
  spec_bind_with (gate_target ha ta)
  spec_bind_with (show (Segment_Descriptor.P.partial kcs.descriptor : Action (BitVec 1)).run b =
    (.ok 1,b) from rfl)
  spec_bind_with (show (Segment_Descriptor.A.partial kcs.descriptor : Action (BitVec 1)).run b =
    (.ok 1,b) from rfl)
  spec_bind_with (get_run b)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector b.SS.selector = .ok false by
    rw [show b.SS = kss from v.extra.ss]; rfl) b)
  spec_bind_with (get_run b)
  spec_bind_with (show (Runtime.readInitialized b.SS.descriptor_valid : Action Bool).run b =
    (.ok true,b) by rw [show b.SS = kss from v.extra.ss]; rfl)
  spec_bind_with (liftM_run_of_ok (show Is_Non_Conforming_Code_Segment kcs = .ok true from rfl) b)
  spec_bind_with (show (Segment_Descriptor.DPL.partial kcs.descriptor : Action (BitVec 2)).run b =
    (.ok 0,b) from rfl)
  spec_bind_with (readControl hb)
  spec_bind_with (get_run b)
  spec_bind_with (get_run b)
  have rsp : RSP.run b = (.ok (if early then (0x1240000 : Addr) else regRsp b),b) := by
    rw [rstack]
    split
    · rename_i eq
      rw [show regRsp b = 0x1240000 from v.extra.rsp eq]
    · rfl
  spec_bind_with rsp
  spec_bind_with (liftM_run_of_ok (show Bit true = .ok 1 from rfl) b)
  spec_bind_with (readControl hb)
  spec_bind_with ist
  cases early
  case' false =>
    spec_bind_with ist
    spec_bind_with (get_run b)
    spec_bind_with (liftM_run_of_ok (limit hb tb) b)
    spec_bind_with (get_run b)
    spec_bind_with (tb.ist2 hb)
    spec_bind_with (show (Segment_Descriptor.DPL.partial kcs.descriptor : Action (BitVec 2)).run d =
      (.ok 0,d) from rfl)
    spec_bind_with (readControl hd)
  all_goals
    spec_bind_with (readControl hd)
    spec_bind_with (size path hd)
    spec_bind_with (liftM_run_of_ok (show Bit true = .ok 1 from rfl) d)
    spec_bind_with (toStack_run path s)
    spec_bind_with (mode ht)
    spec_bind_with (get_run (toStack path s))
    spec_bind_with (extended (toStack path s) s.SS.selector)
    spec_bind_with pushSS
    spec_bind_with (rstack (afterSS path s (toStack path s)))
    spec_bind_with sp.rsp
    spec_bind_with sp.flags
    spec_bind_with (get_run (afterFlags path s (toStack path s)))
    spec_bind_with (extended (afterFlags path s (toStack path s)) s.CS.selector)
    spec_bind_with sp.cs
    spec_bind_with sp.rip
    spec_bind_rfl
    spec_bind_with (reset_code path s)
    spec_bind_with (check (rip := 0x207290) hz ⟨by decide,by decide⟩)
    spec_bind_with (mode hz)
    spec_bind_with (readControl hz)
    spec_bind_with (shadow hz)
    spec_bind_with (readControl hz)
    spec_bind_with dpl
    spec_bind_with (shadow hz)
    spec_bind_with dpl
    spec_bind_with (endbranch hz)
    spec_bind_with dg
    spec_bind_with fl.clearTF
    spec_bind_with (mode hz)
    spec_bind_with fl.clearIF
    spec_bind_with fl.clearVM
    spec_bind_with (clearRF z)
    spec_bind_with fl.clean.clearNT
    spec_bind_with (liftM_run_of_ok (show Is_Conforming_Code_Segment kcs = .ok false from rfl) (clearResumeFlag z))
    spec_bind_with (branch (core_clean hz) 0x207290)
    exact stack_finish path hc v.extra.ss

end Kernel.Proofs.Direct.PrepNmi
