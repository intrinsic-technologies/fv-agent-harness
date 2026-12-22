import Kernel.Proofs.ProcessRunActiveExit
import Kernel.Proofs.UserFaultPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.UserMap (cr3Addr)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (OrphanEntry releaseCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j : Nat}
  {base x y c d : PlatformState} {i t : Fin 16} {v : Int} {hv : Hardware v}

structure AtOrphan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (i : Fin 16) (v : Int) (hv : Hardware v)
    (l : Nat) (c : PlatformState) (j : Nat) (d : PlatformState) : Prop where
  first : Frame (UserRun.Stable i) x.cpu.external y.cpu.external
  entry : ProcEntry i v hv k x y w e sig l c
  path : Span e sig (CleanupStep w e sig) l c j d
  out : OrphanEntry w e i 0x123ff00 0x200d7d c d

namespace AtOrphan
variable (h : AtOrphan w e sig k x y i v hv l c j d)
include h

theorem history : History sig j x d :=
  ⟨CleanupStep.priorBlock h.path h.entry.call.history.prior,h.out.machine.memory,
    h.entry.tables.trans (CleanupStep.tables h.path)⟩

theorem roles : Frame Direct.ProcessRun.RoleBytes x.cpu.external d.cpu.external := by
  refine Frame.trans (h.entry.records.mono ?_) h.out.roles
  rintro p ⟨s,hit⟩
  unfold records
  unfold Window at hit
  omega

end AtOrphan

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
