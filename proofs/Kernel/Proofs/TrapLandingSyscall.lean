import Kernel.Proofs.TrapLandingChecks
import Kernel.Proofs.UserRunIssue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k : Nat} {a b c d z : PlatformState} {i : Fin 16}

theorem Restored.busOff (h : Restored w e i c d z) (off : UserInstr.BusLockOff c.cpu) :
    UserInstr.BusLockOff z.cpu := h.debug.trans off

theorem Restored.tables (h : Restored w e i c d z) :
    Frame BootPT.area d.cpu.external z.cpu.external :=
  h.frame.mono fun _ hp => Direct.Inputs.tables hp

theorem Restored.image (h : Restored w e i c d z) (trap : UserRun.Trap i d) :
    UserState.Image z.cpu.external :=
  ⟨trap.image.boot.frame h.tables,trap.image.devices.frame h.tables,
    fun s => (trap.image.slots s).frame (h.tables.mono (UserState.pages_area s)),
    h.ready.tables.installed⟩

structure AtLstar (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (c d z : PlatformState) : Prop extends Restored w e i c d z where
  intact : Frame Inputs c.cpu.external z.cpu.external
  system : UserState.System z.cpu
  image : UserState.Image z.cpu.external
  holes : UserAccess.Holes z.cpu.external

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
