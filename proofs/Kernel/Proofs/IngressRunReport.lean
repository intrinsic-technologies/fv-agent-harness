import Kernel.Proofs.IngressRunUart
import Kernel.Proofs.IngressRunSwitch
import Kernel.Proofs.ConsoleRunLeafPlan
import Kernel.Proofs.IngressRunQuiet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b a z : PlatformState} {i k : Nat} {I : Invariant} {dest : Destination}
  {t u : BusCpu} {o : StepObs} {r : Cpuid.Registers}

theorem cpuidPublic (ready : CpuBoundary w e a) (clear : ¬ Resume.Pending a)
    (site : a.cpu.RIP = 0x208aec) (leaf : a.cpu.GPR[0].setWidth 32 = 1)
    (ans : Console.Leaf.AnswerAt e a r) (bus : BusStep e a t) : PublicIssue e a t := by
  letI : Bindings := bindAt e a
  have cpu := ready.cpuInput clear
  obtain ⟨v,step,bk,h⟩ := Console.Leaf.run (r := r) cpu ready.vmx site leaf ans
  have eq := RunSecurity.bus_unique (show BusStep e a v from step) bus
  subst v
  intro m st same
  let other : Uart.Bus := ⟨m,st,[],[]⟩
  have alt := cpu.alternate other (fun p hp => same p (support_public p hp))
  obtain ⟨u,next,book,raw⟩ := Console.Leaf.run (r := r) alt ready.vmx site leaf ans
  exact ⟨u,next,h.replay raw (bk.trans book.symm) trivial support_public same rfl rfl⟩

theorem Context.cpuidEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (h : Console.Leaf.Retired w e sig k x z o r)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  have ready := (h.witness.ready.raise (sig k)).cpu
  have eq := view_raise (sig k) x
  have site := (congrArg View.pc eq).trans h.witness.ip
  have leaf : (view (raiseSignal (sig k) x)).regs[0].setWidth 32 = 1 := by
    rw [eq]
    exact h.witness.guard
  obtain ⟨v,issue,bus,_⟩ := h.witness.issued
  exact ctx.publicEffects pre bus (cpuidPublic ready h.witness.clear site leaf h.answer bus)
    ((congrArg (fun q => q.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans ready.free)
    (issue.frame.mono fun p hp mem => support_public p (.workspace mem) hp) left right

theorem Context.reportEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (check : Console.Report.Check dest w e sig b k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases check with (guarded | pause | ⟨ready,⟨_,svc⟩,_⟩) | ⟨_,cpu⟩
  · exact ctx.quietEffects pre guarded.1 left right
  · exact ctx.quietEffects pre pause.quiet left right
  · exact ctx.uartEffects pre ready svc left right
  · exact ctx.cpuidEffects pre cpu left right

end Kernel.Proofs.Direct.RunIngress
