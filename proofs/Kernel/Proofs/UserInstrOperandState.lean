import Kernel.Proofs.UserInstrLive
import Kernel.Proofs.UserAccessSegment

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure OperandState (s : BusCpu) : Prop where
  data : UserAccess.OrdinaryData s
  stack : UserAccess.Ordinary s.SS
  flatStack : s.SS.is_64bit_mode_data_segment = some false
  stackCode : s.SS.is_code = some false
  off : BusLockOff s
  cs : s.CS.selector = 0x2b

variable {s z : BusCpu} {i : Fin 16} {c : Instruction_Context} {seg : Segment}

theorem OperandState.segment [inst : Bindings] (h : OperandState s) (d : DecoderState inst i s)
    (legacy : Prefix.Legacy s c) (which : seg = effSegment c s.DS ∨ seg = effSegment c s.SS)
    (off : Addr) : ∃ a, UserAccess.SegmentOK seg off a := by
  rcases which with rfl | rfl
  · exact UserAccess.effectiveDS h.data d.ready.segments legacy.1 off
  · exact UserAccess.effectiveSS h.data d.ready.segments legacy.1 d.ready.fields
      (by rw [h.stackCode]; rfl) (by rw [h.flatStack]; rfl) off

theorem OperandState.rawStack (h : OperandState s) (ready : FullReady s) (off : Addr) :
    UserAccess.SegmentOK s.SS off off :=
  h.stack.flat (by rw [h.stackCode]; rfl) (by rw [ready.fields.stack]; rfl) h.flatStack off

end Kernel.Proofs.Direct.UserInstr
