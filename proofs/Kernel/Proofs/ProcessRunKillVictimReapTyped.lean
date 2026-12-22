import Kernel.Proofs.ProcessRunKillVictimReap
import Kernel.Proofs.RunGuardPhysicalFaultDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep ExitMachine)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open Kernel.Proofs.Direct.RunGuardCold (ExitReapTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n k : Nat}
  {b d a c : PlatformState} {i p v : Fin 16} {ip : Addr} {t : Nat}

def VictimReaped (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i v : Fin 16)
    (l : Nat) (d : PlatformState) : Resume.Post := fun s u => ∃ jj c q z,
  SlotModel.ReleaseVisit w e sig i v Kill.base 0x201e09 l d jj c ∧
  Retains d.cpu.external c.cpu.external ∧
  Span e sig (FaultDispatch.AvoidTrap.Step
    (ReleaseP (UsedAt (SlotModel.ProcessRun.releasedRam (view d) v Kill.base))) w e sig) l d jj c ∧
  (∀ r, UsedAt c.cpu.external r → UsedAt (SlotModel.ProcessRun.releasedRam (view d) v Kill.base) r) ∧
  Span e sig (FaultDispatch.PrepCleanup.Tick w e sig) jj c q z ∧
  Kill.InactiveExit w e sig l d i v q z ∧
  Span e sig (TrapScanStep w e sig) q z s u ∧
  Span e sig (CleanupStep w e sig) q z s u ∧
  ExitMachine w e u ∧ Trap.Caches z u ∧ SlotModel.DataKept z u ∧ u.cpu.CR3 = z.cpu.CR3 ∧
  u.cpu.RIP = 0x201077 ∧ KeepsRegs [0,1,2] z.cpu.GPR u.cpu.GPR ∧
  Frame Direct.Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external

end Kernel.Proofs.Direct.SlotModel.ProcessKill
