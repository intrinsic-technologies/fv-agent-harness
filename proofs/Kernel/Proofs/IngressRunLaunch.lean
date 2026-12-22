import Kernel.Proofs.IngressRunIret
import Kernel.Proofs.ScheduleRunSegments
import Kernel.Proofs.RegistryReturnPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open PrepJoin.Seg (DataReg)
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z a : PlatformState} {k : Nat} {I : Invariant} {d : DataReg}
  {t u : BusCpu} {o : StepObs} {ip sp fl : Addr} {online : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem nullPublic (cpu : @Schedule.Input (bindAt e a) (input e a))
    (site : Schedule.NullAt a d) :
    PublicIssue e a (d.result (input e a)) := by
  intro m status agree
  letI : Bindings := bindAt e a
  let v : Uart.Bus := ⟨m,status,[],[]⟩
  have frame : Frame Support a.cpu.external m := fun p hp => agree p (support_public p hp)
  have alt := SlotModel.CpuInput.alternate cpu v frame
  refine ⟨_,Schedule.null_step alt site.pc site.ax (site.seg.transfer rfl rfl rfl rfl),?_⟩
  cases d <;> exact ⟨⟨rfl,rfl,fun p hp => (agree p hp).symm⟩,fun _ _ => rfl,rfl⟩

theorem Context.nullEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (ctl : Schedule.Control w e sig k x z o)
    (site : Schedule.NullAt x d)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  let a := raiseSignal (sig k) x
  letI : Bindings := bindAt e a
  have h := ctl.ready.raise (sig k)
  have cpu := h.cpuInput ctl.clear
  have regs : a.cpu.GPR = x.cpu.GPR := congrArg View.regs (view_raise (sig k) x)
  have actual : Schedule.NullAt a d := by
    refine ⟨(congrArg View.pc (view_raise (sig k) x)).trans site.pc,by rw [regs,site.ax],?_⟩
    unfold a
    rcases sig k with _ | (_ | _) <;> exact site.seg.transfer rfl rfl rfl rfl
  refine ctx.publicEffects pre (actual.uniform cpu).1 (nullPublic cpu actual) ?_ ?_ left right
  · cases d <;> exact h.free
  · cases d <;> exact .refl _

theorem Context.launchedEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (post : Registry.Returned w e sig b online ip sp fl (k+1) z)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  obtain ⟨j,a,eq,wait,issue,_⟩ := post.issue
  have ind : k = j := Nat.succ.inj eq
  subst j
  have same : x = a := ctx.left.actual.symm.trans wait.inputState.state
  subst a
  exact ctx.iretEffects pre issue left right

end Kernel.Proofs.Direct.RunIngress
