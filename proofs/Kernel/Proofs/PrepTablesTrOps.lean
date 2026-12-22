import Kernel.Proofs.PrepTablesLdt
import Kernel.Proofs.PrepTablesInstall
import Kernel.Proofs.PrepTablesTask
import Kernel.Proofs.DescriptorReadGdt

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def freeTask := mkBootSeg 0x30 freeWord 0 true false false false

theorem task_cache {tr : Segment} (tags : SystemTags tr) :
    DescriptorRead.loaded tr 0x30 freeWord = freeTask := by
  change {freeTask with
    is_stack := tr.is_stack, is_code := tr.is_code,
    is_64bit_mode_data_segment := tr.is_64bit_mode_data_segment} = _
  rw [tags.1,tags.2.1,tags.2.2]
  rfl

theorem task_base : Get_Segment_Base freeTask = .ok 0x1202000 := by rfl
theorem task_type : Get_Segment_Type freeTask = .ok .System_TSS_Available := by rfl

theorem set_busy (s : Cpu) :
    (Segment_Descriptor.setR.partial freeTask.descriptor 1 : Action _).run s =
      (.ok DescriptorRead.ktr.descriptor,s) := by rfl

variable [inst : Bindings] {s u v w : Cpu}

theorem tr_body (width : inst.processor.config.Max_Linear_Address = 48)
    (lo : (Load_Segment_Descriptor 0x30 s.TR false).run s = (.ok freeTask,u))
    (md : In64BitMode u)
    (hi : (Load_Segment_Descriptor_High 0x30).run u = (.ok 0,v))
    (mode : Current_Mode.run v = (.ok .IA32e_Mode,v))
    (lo' : (Load_Segment_Descriptor 0x30 v.TR false).run v = (.ok freeTask,w))
    (save : (Store_Segment_Descriptor DescriptorRead.ktr false).run w = (.ok (),stored w)) :
    (Instructions.Operations.LTR 0x30).run s =
      (.ok (),{stored w with TR := DescriptorRead.ktr}) := by
  have null : Is_Null_Segment_Selector 0x30 = .ok false := rfl
  have localSel : Is_Local_Segment_Selector 0x30 = .ok false := rfl
  have can := canonical width 0x1202000 (by decide)
  have typ : (Descriptor_High.Type2.partial freeTask.descriptor_high : Action _).run v =
      (.ok 0,v) := rfl
  have present : (Segment_Descriptor.P.partial freeTask.descriptor : Action _).run v =
      (.ok 1,v) := rfl
  unfold Instructions.Operations.LTR
  spec_run_until [Is_Null_Segment_Selector => null, Is_Local_Segment_Selector => localSel,
    MonadState.get => get_run s]
  spec_bind_with lo
  spec_bind_with md
  spec_run_until [Load_Segment_Descriptor_High => hi, Get_Segment_Base => task_base,
    Is_Canonical_Wrt_Max_Size => can, Descriptor_High.Type2.partial => typ,
    Get_Segment_Type => task_type, Current_Mode => mode, Segment_Descriptor.P.partial => present,
    MonadState.get => get_run v]
  spec_bind_with lo'
  spec_bind_with (set_busy w)
  spec_bind_with save
  rfl

omit inst in
theorem tr_privilege (ds : Segment) (mode : Current_Mode.run s = (.ok .IA32e_Mode,s))
    (cpl : s.CPL = 0) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (Check_LTR (legacyContext ds)).run s = (.ok (),s) := by
  have check : (do
      let m ← Current_Mode
      pure ((m == Execution_Mode.Real_Address_Mode) || (m == Execution_Mode.Virtual_8086_Mode))
      : Action Bool).run s = (.ok false,s) := by
    spec_bind_with mode
    rfl
  unfold Check_LTR
  spec_bind_with check
  spec_run [MonadState.get => get_privileged cpl vmx]

theorem tr_ax (ds : Segment) (md : In64BitMode s)
    (mode : Current_Mode.run s = (.ok .IA32e_Mode,s)) (cpl : s.CPL = 0)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (ax : s.GPR[0].setWidth 16 = 0x30) :
    (Op.ltr.execute ds).run s =
      (Instructions.Operations.LTR 0x30).run {s with Next_IP := 0x200254} := by
  have read : (Read_GPR 0 16).run s = (.ok 0x30,s) := by
    rw [readGPR16_run s _ md]
    exact congrArg (fun x => (Except.ok x,s)) ax
  unfold Op.execute Instructions.LTR_GPR16
  spec_bind_with read
  spec_bind_with (tr_privilege ds mode cpl vmx)
  rfl

end Kernel.Proofs.Direct.PrepTables
