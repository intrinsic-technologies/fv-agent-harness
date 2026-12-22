import Kernel.Proofs.SysTransitionAbi
import Kernel.Proofs.NanoTimeConvert

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {i : Fin 16} {s ret : Addr} {x y : View}

theorem dispatch (call : SysTransition.Caller i ret x) (nr : SysTransition.number x = 32) :
    Cert 21 x (SysTransition.Handler x 32 ret) := by
  have path : SysTransition.Route 0x2082af 0x208470 (SysTransition.number x) 10 :=
    nr.symm ▸ SysTransition.routeClockGettime
  apply (SysTransition.select call (by rw [nr]; decide) path).bind (m := 2)
  intro y h
  refine SysTransition.call_handler (n := 32) call h.toArgs ?_ (by decide) h.pc
  intro other
  rw [nr] at other
  exact False.elim ((by decide : (32 : Addr) ≠ 19) other)

def selector (x : View) := SysTransition.saved x 0x248
def destination (x : View) := SysTransition.saved x 0x250

theorem args (h : SysTransition.Handler x 32 ret y) :
    y.regs[6] = selector x ∧ y.regs[2] = destination x ∧ y.regs[4] = x.regs[4] :=
  ⟨(h.args 0).2.1,(h.args 0).2.2.1,h.keep 4 (by decide) (by decide)⟩

theorem pushed_frame (call : SysTransition.Caller i ret x) :
    Frame (fun p => ¬ Window (x.regs[4].toNat-8) 8 p) x.ram (SysTransition.pushed x) := by
  have high := call.hi
  have off := call.sp
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
    (fun p hp l u => hp ⟨by omega,by omega⟩)

theorem dispatch_freq (call : SysTransition.Caller i ret x) (h : SysTransition.Handler x 32 ret y) :
    Direct.NanoTime.mhz y.ram = Direct.NanoTime.mhz x.ram := by
  rw [h.mem]
  apply (pushed_frame call).load
  refine ⟨by decide,by decide,?_⟩
  intro p _ upper
  change p.toNat < 0x20d208 at upper
  have lo := call.lo
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
