import Kernel.Proofs.ColdGuardSlotFcntlTrailPlan
import Kernel.Proofs.ColdGuardSlotFcntlChannels

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Transport Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (ChannelEdge ChannelPath Channels Owners RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (RoleStep Roles)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {b c init : PlatformState} {x y : View} {Q : View → Prop} {p : Fin 16} {ret : Addr}

variable {owner : Owners} {s : TraceStates} {a : Action}

theorem roles_after (prior : Roles s i) (le : i ≤ j) (path : ChannelPath s i j)
    (steps : ∀ t, i ≤ t → t < j → RoleStep (s t) (s (t+1))) : Roles s j := by
  induction le with
  | refl => exact prior
  | @step k lo ih =>
    have before := ih (fun t lt hi => path t lt (by omega)) (fun t lt hi => steps t lt (by omega))
    have skip := (path k lo (Nat.lt_succ_self _)).skip
    exact before.advance (steps k lo (Nat.lt_succ_self _)) (fun _ hit => (skip hit).elim)

variable [Kernel.Proofs.NetworkConfig]

theorem span_result (start : traceWith e sig init i = b) (cov : CoveredPrefix e sig init i)
    (span : Span e sig (Observed w e sig) i b j c) (le : i ≤ j)
    (seen : ∃ t ≤ i, (traceWith e sig init t).cpu.CPL = 3)
    (roles : Roles (traceWith e sig init) i) (old : Channels (traceWith e sig init) i owner)
    (tables : RuntimeTables w b.cpu.external) (u : Updates (view b) p ret c.cpu.external a) :
    ChannelPath (traceWith e sig init) i j ∧ Roles (traceWith e sig init) j ∧
      Channels (traceWith e sig init) j owner := by
  obtain ⟨_,stop,checks⟩ := span.traced start cov
  have path : ChannelPath (traceWith e sig init) i j := fun t l h => (checks t l h).2.1
  have after := roles_after roles le path fun t l h => (checks t l h).2.2
  have actual : Updates (view (traceWith e sig init i)) p ret (traceWith e sig init j).cpu.external a :=
    by rw [start,stop]; exact u
  exact ⟨path,after,actual.channels (by rw [start]; exact tables.balanced) old seen le path after⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
