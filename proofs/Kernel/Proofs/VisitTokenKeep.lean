import Kernel.Proofs.VisitRandomCallPaired
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.RunSecurityDma

namespace Kernel.Proofs.Direct.SlotModel.TokenRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (CodeCheck WithRx TameKcS StoresAvoid trap_bar)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The ordinary copy checks plus the RAM file system's metadata. -/
def Keep (p : Addr) : Prop := StackCopy.PhysKeep p ∨ Direct.FsRun.Metadata p

theorem keep_free : ∀ p, Keep p → ¬ StackCopy.KStack p := by
  rintro p (usual | hmeta)
  · exact StackCopy.PhysKeep.awayStack p usual
  unfold Direct.FsRun.Metadata Window at hmeta
  unfold StackCopy.KStack
  omega

theorem keep_low : ∀ p, Keep p → p.toNat < 2^32 := by
  rintro p (usual | hmeta)
  · exact HighCert.stackPhysKeep_low usual
  unfold Direct.FsRun.Metadata Window at hmeta
  omega

theorem keep_nmi {p : Addr} (hp : Keep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  rcases hp with usual | hmeta
  · exact HighCert.stackPhysKeep_nmi usual
  rw [InterruptFrame.inside]
  unfold Direct.FsRun.Metadata Window at hmeta
  omega

variable [Kernel.Proofs.NetworkConfig]

abbrev BodyTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  CodeCheck (fun _ => False) (RandomRun.UserWrite 0) w e sig
    (WithRx (TameKcS ((0 : Fin 16) ≠ 0) Keep (fun _ => False) (RandomRun.UserWrite 0) w e sig))

theorem widen {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {a c : PlatformState} {o : StepObs} (hw : valid w)
    (hit : BodyTick w e sig k a c o) :
    RandomRow.RandomTick 0 w e sig k a c o ∧ Frame Direct.FsRun.Metadata a.cpu.external c.cpu.external := by
  have sec := (CodeCheck.control hit).1
  obtain ⟨⟨ctrl,⟨⟨⟨avoid,mx⟩,reads⟩,slot⟩,rx⟩,pc⟩ := hit
  have miss : StoresAvoid Direct.FsRun.Metadata e sig k a :=
    fun p v mem hp => avoid p v mem (.inr hp)
  refine ⟨⟨⟨ctrl,⟨⟨⟨fun p v mem hp => avoid p v mem (.inl hp),mx⟩,reads⟩,slot⟩,rx⟩,pc⟩,?_⟩
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays miss
  refine fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec) ?_)
  intro p hmeta nic
  have := RunSecurity.nic_bound hw nic
  unfold Direct.FsRun.Metadata Window at hmeta
  omega

end Kernel.Proofs.Direct.SlotModel.TokenRow
