import Kernel.Proofs.RunServiceReplace
import Kernel.Proofs.SlotModelCounter
import Kernel.Proofs.SysTransitionResume

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.SysTransition (CallFrame OutsideCall FastResult Reloaded)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y z : PlatformState} {k j l : Nat} {next ret : Addr} {off : Nat} {src : BitVec 3}
  {p : Addr} {Q : View → Prop} {m r : Ram} {v u : View} {i : Fin 16}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

abbrev TxCounterBytes := Window 0x62a9e4 4

theorem tx_input (hp : TxCounterBytes p) : Inputs p := by
  unfold TxCounterBytes Window at hp
  exact SlotModel.Workspace.input (.inl (by omega))

theorem tx_restore (result : Reloaded i ret u v) : Frame TxCounterBytes u.ram v.ram := by
  obtain ⟨z,saved,done⟩ := result.copied
  rw [done.ram]
  apply saved.frame.mono
  intro p hp
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Window Schedule.stackTF
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  unfold TxCounterBytes Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem tx_fast (hw : valid w) (mt : Matches v (view x))
    (result : FastResult w x i ret v y) : Frame TxCounterBytes x.cpu.external y.cpu.external := by
  obtain ⟨z,u,copied,last,out⟩ := result.last
  intro p hp
  have input := tx_input hp
  exact (out.frame p (Inputs.stable hw input)).trans
    ((last.mem p input).trans (((tx_restore copied) p hp).trans (mt.mem p input).symm))

end Kernel.Proofs.Direct.RunService
