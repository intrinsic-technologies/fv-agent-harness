import Kernel.Proofs.PortCodecIO
import Kernel.Proofs.Memory

namespace Kernel.Proofs.Direct.PortCodec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {s t : X86.State Ram}

theorem Control.next (ctl : Control s) (ip : Addr) :
    Control {s with Next_IP := ip} :=
  ⟨ctl.paging,ctl.long,ctl.cpl,ctl.cr4,ctl.vmx⟩

section Decode
variable [Bindings]

theorem dispatchOut (ip : Addr) (ctx : Instruction_Context) (rex : ctx.rex2_prefix_present = false)
    (fetch : (Mem_Fetch ip 8).run s = (.ok 0xef,t)) (mode : In64BitMode t) :
    (Decode_Legacy_0 ip ctx).run s = some ((Decode_Legacy_0_Opcode_EF ip ctx).run t) := by
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun h => Bool.false_ne_true (rex.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ fetch, partialSpecM_liftTotal_bind_run _ _ mode]
  rfl

theorem dispatchIn (ip : Addr) (ctx : Instruction_Context) (rex : ctx.rex2_prefix_present = false)
    (fetch : (Mem_Fetch ip 8).run s = (.ok 0xed,t)) (mode : In64BitMode t) :
    (Decode_Legacy_0 ip ctx).run s = some ((Decode_Legacy_0_Opcode_ED ip ctx).run t) := by
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun h => Bool.false_ne_true (rex.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ fetch, partialSpecM_liftTotal_bind_run _ _ mode]
  rfl

omit [Bindings] in
private theorem widen (s : X86.State Ram) (v : BitVec 16) :
    (Std.Bits.Zero_Extend (source_size := 16) v 32 :
      Runtime.SpecM X86.Exception (X86.State Ram) (BitVec 32)).run s = (.ok (v.setWidth 32),s) := by
  simp [x86_runtime, pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure]

omit [Bindings] in
private theorem dxPort (port : UInt16) (dx : s.GPR[2].setWidth 16 = port.toBitVec) :
    DX.run s = (.ok port.toBitVec,s) := by
  rw [dx_run, ← dx]
  rfl

theorem selectOut (ip : Addr) (ctx : Instruction_Context) (lock : ctx.lock_prefix_present = false)
    (mode : In64BitMode s) (port : UInt16) (dx : s.GPR[2].setWidth 16 = port.toBitVec) :
    (Decode_Legacy_0_Opcode_EF ip ctx).run s =
      (Instructions.Operations.OUT (port.toBitVec.setWidth 32)
        (if ctx.operand_size == 16 then 16 else 32)).run {s with Next_IP := BitVec.add ip 1#64} := by
  unfold Decode_Legacy_0_Opcode_EF
  spec_bind_with mode
  spec_bind_rfl!
  spec_bind_rfl!
  spec_bind_rfl
  refine (specM_bind_pure_unit_run _ s).trans ?_
  unfold Instructions.OUT_DX_OeAX
  spec_bind_with (dxPort port dx)
  spec_bind_with (widen s port.toBitVec)
  rw [lock]
  spec_bind_rfl
  rfl

theorem selectIn (ip : Addr) (ds : Segment) (mode : In64BitMode s)
    (port : UInt16) (dx : s.GPR[2].setWidth 16 = port.toBitVec) :
    (Decode_Legacy_0_Opcode_ED ip (legacyContext ds)).run s =
      (Instructions.Operations.IN (port.toBitVec.setWidth 32) 32).run
        {s with Next_IP := BitVec.add ip 1#64} := by
  unfold Decode_Legacy_0_Opcode_ED
  spec_bind_with mode
  spec_bind_rfl!
  spec_bind_rfl!
  spec_bind_rfl
  refine (specM_bind_pure_unit_run _ s).trans ?_
  unfold Instructions.IN_OeAX_DX
  spec_bind_with (dxPort port dx)
  spec_bind_with (widen s port.toBitVec)
  spec_bind_rfl
  rfl

end Decode

end Kernel.Proofs.Direct.PortCodec
