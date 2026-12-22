import Kernel.Proofs.IngressRunLaunch
import Kernel.Proofs.RunNmiInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b a : PlatformState} {k i : Nat} {I : Invariant}
  {t u : BusCpu} {ip sp fl : Addr} {on : Bool}

theorem waitingIssues (h : Registry.Waiting w e sig b on ip sp fl i a)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (fun k x z o => SlotModel.KernelChecked w e sig k x z o ∨
      Registry.Returned w e sig b on ip sp fl (k+1) z) 1 i a
      (Registry.Returned w e sig b on ip sp fl) := by
  refine Live.single (I := Registry.Waiting w e sig b on ip sp fl) (G := Resume.Eligible sig) h ?_ ?_
  · intro k x _ _ now blocked
    have raised := now.inputState.ready.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) x) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨edge,_,post,carry⟩ := now.issue he clear
    exact ⟨_,_,edge,.inr post,post,carry⟩
  · intro k x _ _ now go
    have text : inText x.cpu.RIP := by rw [now.pc]; unfold inText; decide
    obtain ⟨d,v,o,r,p⟩ := SlotModel.kernelHandler he now.inputState.ready
      now.inputState.kernel.segments text go
    exact ⟨_,v,p.kernelDetour.map (fun _ _ _ _ _ chk => .inl (.inl chk)),now.pause p,p.consumes⟩

theorem launchIssues (h : Registry.Scheduled w e sig b on i a)
    (he : EnvValid c6iMetalLayout e)
    (pc : a.cpu.RIP = 0x201fc1) (r12 : a.cpu.GPR[12] = SlotModel.Schedule.stride 0)
    (tf : a.cpu.GPR[3] = Schedule.stackTF) (rsp : a.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad a.cpu.external 0x123ff48 64 = 0x2071e4)
    (role : RoleLoader.Context a.cpu.external 0 ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (cur : memLoad a.cpu.external 0x20d1f0 32 = 0) :
    Resume.PlanCost e sig (fun k x z o => SlotModel.KernelChecked w e sig k x z o ∨
      Registry.Returned w e sig b on ip sp (SysTransition.sanitize 2) (k+1) z) 157 i a
      (Registry.Returned w e sig b on ip sp (SysTransition.sanitize 2)) := by
  have handler : SlotModel.KernelHandler w e sig := SlotModel.kernelHandler he
  have restore := h.initial_return handler pc r12 tf rsp rd role ipLow spLow root cur
  refine (restore.map (Q := fun k x z o => SlotModel.KernelChecked w e sig k x z o ∨
    Registry.Returned w e sig b on ip sp (SysTransition.sanitize 2) (k+1) z)
    (fun _ _ _ _ _ check => .inl check)).bind (m := 1) ?_
  rintro j c ⟨scheduled,_,_,ipC,ax,rootC,current,stack,_⟩
  exact waitingIssues ⟨scheduled,ipC,ax,rootC,current,stack⟩ he

theorem Context.launchCut (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (cut : RunNmi.During e sig b i a 157
      (Registry.Returned w e sig b on ip sp (SysTransition.sanitize 2)) k)
    (h : Registry.Scheduled w e sig b on i a)
    (pc : a.cpu.RIP = 0x201fc1) (r12 : a.cpu.GPR[12] = SlotModel.Schedule.stride 0)
    (tf : a.cpu.GPR[3] = Schedule.stackTF) (rsp : a.cpu.GPR[4] = 0x123ff20)
    (rd : memLoad a.cpu.external 0x123ff48 64 = 0x2071e4)
    (role : RoleLoader.Context a.cpu.external 0 ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (cur : memLoad a.cpu.external 0x20d1f0 32 = 0)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  have plan := launchIssues h ctx.left.initial.2.1 pc r12 tf rsp rd role ipLow spLow root cur
  have here : Resume.Boundary I w e sig b k x :=
    ⟨ctx.left.initial,ctx.left.covered,ctx.left.actual,ctx.left.inv,ctx.left.intact,ctx.left.cfg⟩
  rcases cut.checked plan here left.retire with kernel | post
  · exact ctx.splitFilter left right fun normal => RunNmi.kernelEffects kernel ctx normal pre left right
  · exact ctx.launchedEffects pre post left right

end Kernel.Proofs.Direct.RunIngress
