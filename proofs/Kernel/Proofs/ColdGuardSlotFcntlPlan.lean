import Kernel.Proofs.ColdGuardSlotFcntl
import Kernel.Proofs.SysTransitionPost
import Kernel.Proofs.SysTransitionTarget

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {x y z u : View} {p : Fin 16} {ret : Addr}

structure Scheduled (x : View) (p : Fin 16) (ret : Addr) (z : View) : Prop extends
    Updates x p ret z.ram (action x p) where
  pc : z.pc = ret
  sp : z.regs[4] = x.regs[4]+8
  result : z.regs[0] = (action x p).ax
  regs : KeepsRegs [0,1,4,8] x.regs z.regs
  top : memLoad z.ram 0x123ff48 64 = memLoad x.ram 0x123ff48 64

theorem Post.actual (post : Post x p ret y) (mt : Matches y z) :
    Scheduled x p ret z := by
  exact ⟨post.updates.frame mt.mem,mt.pc.trans post.pc,by rw [mt.regs,post.sp],
    by rw [mt.regs,post.result],by rw [mt.regs]; exact post.regs,
    (mt.mem.load (by direct_bounds)).trans post.top⟩

theorem caller (call : SysTransition.Caller p ret x) (stack : Stack x.regs[4])
    (h : SysTransition.Handler x 29 ret y) : Caller y p ret :=
  ⟨(h.keep 7 (by decide) (by decide)).trans call.proc,
    by rw [h.keep 4 (by decide) (by decide)]; exact stack,call.low,h.word⟩

theorem handler (call : SysTransition.Caller p ret x) (stack : Stack x.regs[4])
    (h : SysTransition.Handler x 29 ret y) :
    Cert (cost y p) y (Post y p ret) :=
  sys_fcntl h.pc (caller call stack h)

theorem fresh (f : SysTransition.Fresh p u x) (h : SysTransition.Handler x 29 0x200cae y) :
    Cert (cost y p) y (Post y p 0x200cae) :=
  handler f.toCaller (by rw [f.spAt,Stack]; decide) h

theorem Scheduled.reply (post : Scheduled y p 0x200cae z) (f : SysTransition.Fresh p u x)
    (h : SysTransition.Handler x 29 0x200cae y) :
    SysTransition.Reply p z ∧ memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
  refine ⟨⟨post.pc,?_,?_,?_⟩,?_⟩
  · rw [post.sp,h.keep 4 (by decide) (by decide),f.spAt]; rfl
  · exact (post.regs 3 (by decide) (by decide)).trans ((h.keep 3 (by decide) (by decide)).trans f.bx)
  · exact (post.regs 15 (by decide) (by decide)).trans ((h.keep 15 (by decide) (by decide)).trans f.stride)
  · rw [post.top,h.mem,SysTransition.pushed]
    refine (read_past _ _ _ _ _ ?_).trans f.ret.read
    rw [f.spAt]; decide

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
