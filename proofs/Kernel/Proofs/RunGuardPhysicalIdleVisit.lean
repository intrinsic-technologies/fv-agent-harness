import Kernel.Proofs.RunGuardPhysicalGuard
import Kernel.Proofs.AssemblyVisitUses

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick familyPoll)
open NetRun.DenialVisit (AtCut PhysicalPlan VisitInvariant GuardedUpdate)
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}

theorem ScanLog.vacantUpdate (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (checks : StrongTick w e sig b k (traceWith e sig b k)
        (traceWith e sig b (k+1)) (obsWith e sig b k) ∧
      RunService.GuardedCpu w e sig k (traceWith e sig b k)
        (traceWith e sig b (k+1)) (obsWith e sig b k))
    (priv : (traceWith e sig b (k+1)).cpu.CPL = 0)
    (fr : Frame ScanLog.kept (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external)
    (skip : Registry.PC.skip (traceWith e sig b k))
    (rx : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (rows : SlotModel.SysTransition.RowsAt e sig b k)
    (io : NetRun.GuardedAt e sig b k (traceWith e sig b k)) :
    GuardedUpdate VisitInvariant w e sig b k := by
  have clock := fr.mono (Q := SlotModel.NanoTime.Sys.clockBytes) fun _ hp => ScanLog.clock hp
  have pid := fr.mono (Q := Window 0x20d1f4 4) fun _ hp => ScanLog.counter hp
  have roles := fr.mono (Q := ProcessRun.RoleBytes) fun _ hp => .inl (.inl hp)
  exact ⟨(RestoreFrame.scan fr skip).site rx checks.2.priv io rows,
    fun cal => cal.frame (Nat.le_succ k) clock,fun old => old.frame roles pid,
    VisitInvariant.ordinary hb edge checks.2 checks.1.1.2 priv roles pid clock⟩

end Kernel.Proofs.Direct.RunGuardCold
