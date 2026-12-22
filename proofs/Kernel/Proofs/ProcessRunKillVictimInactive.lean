import Kernel.Proofs.ProcessRunKillVictimExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep Origin OutsideCall GuardBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr} {t : Nat}

namespace AtVictim
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem current : ramReadU32 d.cpu.external lm.currentSlotAddr = i.val.toUInt32 := by
  refine (SysTransition.same_current (h.frame.mono fun p hp =>
    ⟨⟨guard_outside_kill hp i,?_⟩,hp.input⟩)).trans h.issued.start.origin.current
  rcases hp with cur | ⟨_,role⟩ <;> unfold Window at * <;> omega

end AtVictim

end Kernel.Proofs.Direct.SlotModel.ProcessKill
