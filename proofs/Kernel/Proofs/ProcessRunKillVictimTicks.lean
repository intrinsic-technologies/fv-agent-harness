import Kernel.Proofs.ProcessRunKillVictimCall
import Kernel.Proofs.ProcessRunKillScanStrong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep Origin)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def VictimCallAt (s : TraceStates) (k : Nat) (i : Fin 16) (t : Nat) : Prop :=
  (s k).cpu.GPR[6] = 9 ∧ ¬ BadPid (s k).cpu.GPR[7] ∧
  Victim (s k).cpu.external ((s k).cpu.GPR[7].setWidth 32) (entryAddr i) (s k).cpu.GPR[6] t

def victimAddr (t : Nat) : Addr := scanRow t + 0x20d210

def victimCost (s : TraceStates) (k : Nat) : Nat :=
  185 + (11 + (2 + (4 + (loopCost (s k).cpu.external ((s k).cpu.GPR[7].setWidth 32) 16 0 +
    outCost (fun _ => 12) (s k).cpu.external ((s k).cpu.GPR[7].setWidth 32) 16 0))))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {s : TraceStates} {x : View} {t : Nat}

structure AtVictim (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip : Addr) (t : Nat) (l : Nat)
    (d : PlatformState) : Prop where
  issued : IssuedCall w e sig b j i n ip
  covered : CoveredPrefix e sig b l
  state : traceWith e sig b l = d
  history : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d
  length : j + 203 ≤ l
  selected : SlotModel.Selected w e i d
  conditions : UserRun.Conditions w sig l d
  pc : d.cpu.RIP = 0x200f70
  sp : d.cpu.GPR[4] = 0x123fed8
  arg : d.cpu.GPR[7] = victimAddr t
  signal : d.cpu.GPR[6] = 9
  ret : memLoad d.cpu.external 0x123fed8 64 = 0x201e09
  frame : Frame (fun p => (outsideKill i p ∧ ¬ Window 0x123fed8 8 p) ∧ Inputs p)
    (traceWith e sig b j).cpu.external d.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem victimCost_bound : 202 ≤ victimCost s j := by
  unfold victimCost
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessKill
