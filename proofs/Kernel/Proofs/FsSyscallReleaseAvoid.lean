import Kernel.Proofs.FsSyscallNoAllocUsed
import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.ProcessRingsRows

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe.Linked
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a c : PlatformState} {o : StepObs} {U : Fin 4 → Prop}

def UsedBytes (U : Fin 4 → Prop) (p : Addr) : Prop :=
  ∃ q : Fin 4, U q ∧ (Window (0x212960 + 0x1018*q.val) 4 p ∨ BootRow q p)

theorem UsedBytes.input {p : Addr} (hp : UsedBytes U p) : Inputs p := by
  obtain ⟨q,_,win | row⟩ := hp
  · have := q.isLt
    unfold Window at win
    exact Kernel.Proofs.Registry.PC.Journal.kept_input (.inr (.inr ⟨by omega,by omega⟩))
  · have := row.bounds
    exact Kernel.Proofs.Registry.PC.Journal.kept_input (.inr (.inr ⟨by omega,by omega⟩))

theorem NoAllocationOn.ofFrame (fr : Frame (UsedBytes U) m n) : NoAllocationOn U m n := by
  intro q hq h
  unfold UsedAt at h ⊢
  rw [used_count,count] at h ⊢
  have bounds := pipeField_toNat (i := q.val) (off := 0) (by omega)
  have inside : Inside (UsedBytes U) (pipeField q.val 0) (32/8) :=
    ⟨by omega,by omega,fun p lo hi => ⟨q,hq,.inl (by unfold Window; omega)⟩⟩
  exact (fr.load inside).symm.trans h

def ReleaseP (U : Fin 4 → Prop) (p : Addr) : Prop :=
  Kernel.Proofs.Registry.roleBytes p ∨ UsedBytes U p

theorem ReleaseP.input {p : Addr} (hp : ReleaseP U p) : Inputs p := by
  rcases hp with role | used
  · exact Kernel.Proofs.Registry.PC.Journal.kept_input (.inl role)
  · exact used.input

namespace ReleaseStep
variable [Kernel.Proofs.NetworkConfig]
variable (h : Kernel.Proofs.Registry.PC.Avoid.Step (ReleaseP U) w e sig k a c o)
include h

theorem noAlloc : NoAllocationOn U a.cpu.external c.cpu.external :=
  .ofFrame (h.1.frame.mono fun _ hp => .inr hp)

theorem roles : Frame Kernel.Proofs.Registry.roleBytes a.cpu.external c.cpu.external :=
  h.1.frame.mono fun _ hp => .inl hp

end ReleaseStep

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
