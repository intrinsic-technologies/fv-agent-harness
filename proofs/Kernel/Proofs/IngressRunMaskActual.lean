import Kernel.Proofs.IngressRunMaskPlan
import Kernel.Proofs.IngressRunMaskSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions IngressFilter
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b : PlatformState} {i p j : Nat} {I : Invariant} {t u : BusCpu}
  {c : RxCompletion} {cs ds : List RxCompletion} {whole : Bool}

omit [Kernel.Proofs.NetworkConfig] in
open SlotModel.NetRun.Rx in
theorem maskSites : MaskSites := ⟨ip2097bd,ip2097c0,ip2097c3,ip209810⟩

theorem InFilter.retire (h : InFilter w e rx sig b i x y)
    (ctx : Context I FilterControl w e rx sig b i x y)
    (left : BusStep e (raiseSignal (sig i) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig i) y) u) :
    Effects FilterControl w e rx sig b i x y t u :=
  h.effects maskSites ctx left right

omit [Kernel.Proofs.NetworkConfig] in
theorem CpuEq.kernel (h : CpuEq x y) (state : SlotModel.KernelState x) : SlotModel.KernelState y := by
  have cs : y.cpu.CS = x.cpu.CS := (congrArg (·.CS) h).symm
  have ss : y.cpu.SS = x.cpu.SS := (congrArg (·.SS) h).symm
  exact ⟨cs.symm ▸ state.cs,ss.trans state.ss,state.data.transfer
    (congrArg (·.DS) h).symm (congrArg (·.ES) h).symm
    (congrArg (·.FS) h).symm (congrArg (·.GS) h).symm⟩

structure FilterEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) : Prop where
  ready : SlotModel.HighCert.Ready w e x
  state : SlotModel.KernelState x
  installed : Installed x.cpu.external (effectiveCfg pin w.deviceMac)
  ip : x.cpu.RIP = 0x207560
  config : x.cpu.GPR[7] = cfgPtr
  stack : Inside Inputs (view x).sp 8
  ret : memLoad x.cpu.external (view x).sp 64 = 0x2097bd
  packet : ∃ p c cs, ∃ whole : Bool, RunService.Reading e sig b p c cs i x ∧
    (whole = true ↔ RunService.Ends c) ∧ x.cpu.GPR[15] = (if whole then 1 else 0) ∧
    x.cpu.GPR[6] = RunService.source c ∧ x.cpu.GPR[2].toNat = c.len

end Kernel.Proofs.Direct.RunIngress
