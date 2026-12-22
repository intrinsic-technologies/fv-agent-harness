import Kernel.Proofs.UserFaultOrphanTicks
import Kernel.Proofs.UserFaultReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (exitStatus)
open Kernel.Proofs.Direct.ProcessRun (lm RoleBytes fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.Schedule (Parked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j n m : Nat}
  {base x y c d u z : PlatformState} {i t : Fin 16} {v : Int} {hv : Hardware v}
  {pid code : BitVec 32} {answer : Addr}

structure AfterScan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (code : BitVec 32) (j : Nat) (d : PlatformState)
    (n : Nat) (u : PlatformState) (m : Nat) (z : PlatformState) : Prop where
  scan : Span e sig (CleanupStep w e sig) j d n u
  mem : Frame Direct.Inputs (ProcessRun.Orphan.result d.cpu.external i code) u.cpu.external
  caches : Trap.Caches d u
  tail : Span e sig (Trap.ProtectedStep w e sig) n u m z
  sched : AtScheduler w e sig m u z
  control : RunControl z

namespace AfterScan
variable (h : AfterScan w e sig i code j d n u m z)
include h

theorem path : Span e sig (CleanupStep w e sig) j d m z :=
  h.scan.trans (h.tail.map fun _ _ _ _ _ hit => CleanupStep.trap hit.1)

theorem tables : UserRun.TableFrame d z := CleanupStep.tables h.path

theorem recordsFrame :
    Frame records (ProcessRun.Orphan.result d.cpu.external i code) z.cpu.external := by
  refine Frame.trans (h.mem.mono ?_) h.sched.run.records
  intro p hp
  apply hp.input.resolve_right
  unfold Trap.Ist
  unfold records at hp
  omega

theorem roles : Frame RoleBytes (ProcessRun.Orphan.result d.cpu.external i code) z.cpu.external := by
  apply h.recordsFrame.mono
  rintro p ⟨s,hit⟩
  unfold records
  unfold Window at hit
  omega

end AfterScan

namespace AtOrphan
variable (h : AtOrphan w e sig k x y i v hv l c j d)
  (out : AfterScan w e sig i (exitStatus (view c)) j d n u m z)
include h out

theorem schedulerTables : UserRun.TableFrame x z := h.history.tables.trans out.tables

theorem schedulerLive (t : Fin 16) :
    Transport.live lm z t ↔ t ≠ i ∧ Transport.live lm x t := by
  refine (ProcessRun.Orphan.survivors (b := d) out.roles t).trans (and_congr_right fun _ => ?_)
  exact (ProcessRun.Orphan.frame_live h.roles t).trans
    (ProcessRun.Orphan.frame_live (c := x) (.refl _) t).symm

end AtOrphan

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
