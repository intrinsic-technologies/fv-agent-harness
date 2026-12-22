import Kernel.Proofs.SysTransitionAnswer
import Kernel.Proofs.SlotModelSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule (procTF)
open Kernel.Proofs.Direct.SysTransition (sanitize returnFlags fetchedFlags savedRegs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure FastResult (w : InitialWorld) (b : PlatformState) (i : Fin 16) (ret : Addr)
    (x : View) (c : PlatformState) : Prop where
  data : DataKept b c
  last : ∃ a y, Reloaded i ret x y ∧ Matches y (view a) ∧
    Returned w a i y (procWord i x.ram 19) c

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {ret ip r : Addr} {x z : View} {k : Nat}

theorem FastResult.source (h : FastResult w b i ret x c) : UserRun.Source i c := by
  obtain ⟨_,_,_,_,r⟩ := h.last
  exact r.source

theorem FastResult.rax (h : FastResult w b i ret x c) :
    regRax c.cpu = memLoad x.ram (procTF i + 112) 64 := by
  obtain ⟨_,_,p,_,q⟩ := h.last
  exact (congrArg (·[0]) q.regs).trans p.rax

theorem FastResult.frame (h : FastResult w b i ret x c) :
    c.cpu.RIP = procWord i x.ram 17 ∧ regRsp c.cpu = procWord i x.ram 20 ∧
    c.cpu.RFLAGS = returnFlags (sanitize (procWord i x.ram 19)) := by
  obtain ⟨_,_,p,_,q⟩ := h.last
  exact ⟨q.pc.trans p.rcx,(congrArg (·[4]) q.regs).trans p.rsp,q.flags⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
