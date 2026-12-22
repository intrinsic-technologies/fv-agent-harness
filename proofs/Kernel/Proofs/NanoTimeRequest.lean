import Kernel.Proofs.NanoTimeFields
import Kernel.Proofs.UserRunBacking
import Kernel.Proofs.UserStateTree

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NanoTime.Sys (CopyInput)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {s ret tick : Addr} {u : Fin 16} {x y z : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b₀ b : PlatformState}

structure Request (u : Fin 16) (s ret : Addr) (x : View) (tick : Addr) (z : View) : Prop where
  stack : Direct.NanoTime.Sys.Stack s
  top : x.regs[4] = s+64
  entered : ∃ y, Selected u s ret x y ∧ CopyInput s ret y tick z
  layout : UserMap.LayoutWords z.ram
  image : UserState.Image z.ram
  backed : UserRun.SlotBacked z.ram u
  frame : Frame (fun p => Inputs p ∧ ¬ Window s.toNat 64 p) x.ram z.ram
  slots : ∀ v, Frame (c6iMetalLayout.slotRange v).contains x.ram z.ram

theorem Request.args (r : Request u s ret x tick z) :
    z.pc = 0x205b90 ∧ z.regs[4] = s ∧ z.regs[7] = Transport.proc .pinned u ∧
    z.regs[6] = destination x ∧ z.regs[2] = s+16 ∧ z.regs[1] = 16 ∧
    memLoad z.ram s 64 = 0x206e46 := by
  obtain ⟨_,sel,src⟩ := r.entered
  exact ⟨src.pc,src.sp,src.di.trans sel.proc,src.si.trans sel.dest,src.dx,src.cx,src.fetch⟩

theorem Request.buffer (r : Request u s ret x tick z) :
    HighCert.Read z.ram (s+16) (s+16) 16 ∧
    (∀ k, k < 16 → peek z.ram (s+16+bump k) = some (fieldByte x tick k)) ∧
    (∀ k, k < 16 → ¬ HighCert.Dma (s+16+bump k)) ∧
    Separate (s-88) 96 (s+16) 16 ∧
    Separate (s+16) 16 (c6iMetalLayout.slotRange u).base (c6iMetalLayout.slotRange u).size := by
  obtain ⟨_,sel,src⟩ := r.entered
  exact ⟨src.buffer,sel.bytes src,r.stack.noDma,r.stack.separate,r.stack.userBuffer u⟩

theorem Request.restore (r : Request u s ret x tick z) :
    Direct.NanoTime.Sys.Words s ret x z.ram ∧ z.regs[12] = x.regs[12] ∧
      z.regs[13] = x.regs[13] := by
  obtain ⟨_,sel,src⟩ := r.entered
  exact ⟨sel.words src,src.r12.trans (sel.regs 12 (by decide) (by decide)),
    src.r13.trans (sel.regs 13 (by decide) (by decide))⟩

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
