import Kernel.Proofs.ProcessOutScheduleChoiceSpec
import Kernel.Proofs.ProcessFilesPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192

def PoolBytes (p : Addr) : Prop := FsRun.TableBytes p ∨ c6iMetalLayout.ramfsPool.contains p

def PoolLaw (R : Relation) : Prop :=
  ∀ {s : TraceStates} {k : Nat},
    Frame PoolBytes (s k).cpu.external (s (k+1)).cpu.external → R s k (k+1)

def ChoicePoolLaw (R : Relation) (T : Target) : Prop :=
  RowRelation R → PoolLaw R → RejectCutsOf R T → ChoiceCutOf R T

omit [Kernel.Proofs.NetworkConfig] in
theorem tablePool {R : Relation} (rule : TableLaw R) : PoolLaw R := by
  intro s k fr
  exact rule (fr.mono fun _ hp => .inl hp)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {o : StepObs}

theorem kernelPool (hw : valid w) (step : SlotModel.KernelChecked w e sig k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external :=
  (SlotModel.ClockRow.checkedOutside step).mono fun _ hp => ProcessFiles.poolOutside hw hp

theorem trapPool (hw : valid w) (step : SlotModel.Trap.Checked w e sig k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  apply step.outside.mono
  intro p hp
  have outside := ProcessFiles.poolOutside hw hp
  refine ⟨outside.1,?_⟩
  rintro (ws | ist)
  · exact outside.2 ws
  have bound : 0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 := hp
  unfold SlotModel.Trap.Ist at ist
  omega

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
