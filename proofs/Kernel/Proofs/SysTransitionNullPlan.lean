import Kernel.Proofs.SysTransitionNullAt
import Kernel.Proofs.SlotModelReturnPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SysTransition.FromTrap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel (Kept DataKept ReturnView Returned memoryStable)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {x : View} {f : Addr} {o : StepObs}

inductive ResumeStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (f : Addr) : Check
  | pause {k : Nat} {a c : PlatformState} {o : StepObs} : SlotModel.Trap.Interruption w e sig k a c o →
      ResumeStep w e sig i f k a c o
  | sysret {k : Nat} {b : PlatformState} : SlotModel.Ready w e b → At w e (raiseSignal (sig k) b) i f →
      ResumeStep w e sig i f k b (resumed e (raiseSignal (sig k) b))
        (observed e (raiseSignal (sig k) b))

namespace ResumeStep
variable (h : ResumeStep w e sig i f k b c o)
include h

theorem live : Live.Tracked w e sig k b c o := by
  cases h with
  | pause p => exact p.live
  | sysret _ q => exact q.tracked

theorem root : c.cpu.CR3 = b.cpu.CR3 := by
  cases h with
  | pause p => exact p.root
  | sysret _ _ => exact (Kept.raise b (sig k)).root

theorem priv : b.cpu.CPL = 0 := by
  cases h with
  | pause p => exact p.priv.1
  | sysret ready _ => exact ready.core.priv

theorem modelReplay : BootPair.ModelReplay w e sig k b := by
  cases h with
  | pause p => exact p.modelReplay
  | sysret _ q => exact q.modelReplay

theorem replays : MacLog.Replays e (raiseSignal (sig k) b) := by
  cases h with
  | pause p => exact p.replays
  | sysret _ q => exact .unchanged q.bus rfl
end ResumeStep

theorem At.source (q : At w e a i f) (ctx : Context a)
    (mem : UserRun.UserMemory a.cpu.external)
    (off : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0) :
    UserRun.Source i (resumed e a) := by
  have ha := q.runtime
  have frame : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
      a.cpu.external (resumed e a).cpu.external := q.serviced.frame
  have memory := memoryStable ha.world mem (frame.mono fun _ hp => hp.2)
    (ha.backed.service ha.world frame)
  have flags : (resumed e a).cpu.RFLAGS = returnFlags (sanitize f) :=
    leave_flags (s := input e a) q.flags
  refine ⟨q.slot,memory,q.roles,ctx.data.transfer rfl rfl rfl rfl,rfl,rfl,
    ha.event,ha.run.sti,ha.free,?_,?_,ha.aet,ha.run.taskSwitch,ha.run.breakpoint,
    ha.run.busLock,ha.run.msr,off,canonical_user q.target⟩
  · rw [flags]; exact returned_clear f (by decide)
  · rw [flags]; exact returned_clear f (by decide)

theorem At.returned (q : At w e (raiseSignal (sig k) a) i f) (ctx : Context a)
    (mem : UserRun.UserMemory b.cpu.external) (data : DataKept b a)
    (mx : a.cpu.MXCSR = b.cpu.MXCSR) (off : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (hf : Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    (mt : Matches x (view a)) : Returned w b i x f (resumed e (raiseSignal (sig k) a)) := by
  let y := raiseSignal (sig k) a
  have hy := q.runtime
  have atY : Frame (Resume.StableByte w) b.cpu.external y.cpu.external := by
    rw [show y.cpu.external = a.cpu.external from (raised_fields (sig k) a).2.2.2.2.1]
    exact hf
  have dataY : DataKept b y := data.trans (.raise a _)
  have offY : y.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [dataY.debugctl]; exact off
  have frame : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
      y.cpu.external (resumed e y).cpu.external := q.serviced.frame
  have regs : y.cpu.GPR = x.regs := (congrArg View.regs (view_raise (sig k) a)).trans mt.regs
  exact ⟨q.source (ctx.raise _) (memoryStable hy.world mem atY hy.backed) offY,
    rfl,dataY.trans ⟨rfl,rfl,rfl,rfl,rfl⟩,(SlotModel.raised_mxcsr a (sig k)).trans mx,
    congrArg (·[1]) regs,regs,leave_flags (s := input e y) q.flags,
    atY.trans (frame.mono fun _ hp => hp.2),Nmi.liveImmutable hy.world hy.code frame,
    Nmi.livePresent hy.world hy.present frame,q.serviced.precise⟩

end Kernel.Proofs.Direct.SysTransition.FromTrap
