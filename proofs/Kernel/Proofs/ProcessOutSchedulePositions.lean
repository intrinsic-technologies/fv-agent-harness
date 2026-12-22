import Kernel.Proofs.ProcessOutSchedulePool
import Kernel.Proofs.ProcessOutScheduleReturn
import Kernel.Proofs.PrepMapSeekChoice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192

def PositionBytes (p : Addr) : Prop := ReadByte p ∨ c6iMetalLayout.ramfsPool.contains p

def PositionLaw (R : Relation) : Prop :=
  ∀ {s : TraceStates} {k : Nat},
    Frame PositionBytes (s k).cpu.external (s (k+1)).cpu.external → R s k (k+1)

def ChoicePositionLaw (R : Relation) (T : Target) : Prop :=
  RowRelation R → PositionLaw R → RejectCutsOf R T → ChoiceCutOf R T

omit [Kernel.Proofs.NetworkConfig] in
theorem poolPosition {R : Relation} (rule : PoolLaw R) : PositionLaw R := by
  intro s k fr
  apply rule
  apply fr.mono
  rintro p (tab | pool)
  · exact .inl (.inl tab)
  exact .inr pool

omit [Kernel.Proofs.NetworkConfig] in
theorem positionKept {p : Addr} (hp : ReadByte p) : Return.kept p := by
  rcases hp with tab | ofile
  · exact Return.table tab
  exact .inl (.inr (.inr (by omega)))

omit [Kernel.Proofs.NetworkConfig] in
theorem positionStable {m n : Ram} {w : InitialWorld} (hw : valid w)
    (fr : Frame (Resume.StableByte w) m n) : Frame PositionBytes m n := by
  apply fr.mono
  rintro p (tab | pool)
  · exact Inputs.stable hw (SlotModel.SysSeek.ReadByte.input tab)
  exact (ProcessFiles.poolOutside hw pool).1

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
