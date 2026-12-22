import Kernel.Proofs.AssemblyTransport
import Kernel.Proofs.RunGuardAdminCount
import Kernel.Proofs.HighCopyIngressBacking
import Kernel.Proofs.NanoTimeReply
import Kernel.Proofs.ClockCall.Boot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open BootPair (VisitAt)
open RunGuardCold (adminPath ParkHandler)
open SlotModel.NanoTime.Sys (ClockBase clockBytes)
open SlotModel.SysTransition (procWord handler)
open SlotModel.Schedule (roundSlot)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l d : Nat} {i : Fin 16} {o : StepObs} {poll : Invariant}

def Calibrated (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Resume.Post :=
  fun k x => ∃ t, (62 ≤ t ∧ Calibration.BootReading e sig b t) ∧
    t ≤ k ∧ ClockBase e sig b t x.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Calibrated.rate (h : Calibrated e sig b k x) : NanoTime.mhz x.cpu.external = 2900 := by
  obtain ⟨_,_,_,base⟩ := h
  exact base.rate

omit [Kernel.Proofs.NetworkConfig] in
theorem Calibrated.nonzero (h : Calibrated e sig b k x) : NanoTime.mhz x.cpu.external ≠ 0 := by
  rw [h.rate]
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem Calibrated.frame (h : Calibrated e sig b k x) (le : k ≤ l)
    (fr : Frame clockBytes x.cpu.external y.cpu.external) : Calibrated e sig b l y := by
  obtain ⟨t,lo,hi,base⟩ := h
  exact ⟨t,lo,Nat.le_trans hi le,base.frame fr⟩

theorem Calibrated.user (h : Calibrated e sig b k x)
    (step : UserRun.UserEdge w e sig b i k x y o) : Calibrated e sig b (k+1) y := by
  apply h.frame (Nat.le_succ _)
  apply step.frame.mono
  intro p hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold clockBytes Window at hp
  omega

def ClockPoint (x : PlatformState) : Prop :=
  x.cpu.CPL = 3 ∨ x.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip ∨ x.cpu.RIP = handler 30

def ClockCut (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Resume.Post :=
  fun k x => ClockPoint x → (∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3) →
    Calibrated e sig b k x

omit [Kernel.Proofs.NetworkConfig] in
theorem Calibrated.cut (h : Calibrated e sig b k x) : ClockCut e sig b k x :=
  fun _ _ => h

end Kernel.Proofs.Direct.NetRun
