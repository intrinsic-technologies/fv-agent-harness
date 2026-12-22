import Kernel.Proofs.ProcessOutsideDispatch
import Kernel.Proofs.ProcessOutsideRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Save
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition.Driver
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def Words (p : Addr) : Prop := Framed.Words p ∨ FsRun.Metadata p

omit [Kernel.Proofs.NetworkConfig] in
theorem Words.input (p : Addr) (hp : Words p) : Inputs p :=
  hp.elim (Framed.Words.input p)
    (fun h => FsRun.Records.input (FsRun.TableBytes.records (.inl h)))

omit [Kernel.Proofs.NetworkConfig] in
theorem sub (p : Addr) (hp : SlotModel.SysTransition.Driver.Protected p ∨ Words p) :
    Save.Protected p := by
  rcases hp with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

copy_replay Kernel.Proofs.OutsideFollow [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Words =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Words,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Words.input =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Words.input
] in Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.follow
     Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.follow

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {i : Fin 16} {k n : Nat} {o : StepObs} {x : View} {Q : View → Prop}

theorem follow (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (proof : Save.Safe.Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (WithMetadata (Framed.Step w e sig)) n k a (fun _ c =>
      SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have run := Kernel.Proofs.OutsideFollow.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.follow
    (k := k) (sig := sig) he sel (proof.mono sub) mt
  exact run.map fun _ _ _ _ _ h =>
    ⟨⟨h.1,h.2.1.mono (fun _ hp => .inl hp),h.2.2⟩,h.2.1.mono fun _ hp => .inr hp⟩

theorem fileFollow (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (proof : Save.Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (WithMetadata (ProcessFiles.WithBefore (Framed.Step w e sig))) n k a
      (fun _ c => SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
        ∃ y, Q y ∧ Matches y (view c)) := by
  have run := Kernel.Proofs.OutsideFollow.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.follow
    (k := k) (sig := sig) he sel (proof.mono sub) mt
  exact run.map fun _ _ _ _ _ h =>
    ⟨⟨⟨h.1.1,h.1.2.1.mono (fun _ hp => .inl hp),h.1.2.2⟩,h.2⟩,
      h.1.2.1.mono fun _ hp => .inr hp⟩

end Kernel.Proofs.Direct.ProcessOutside.Save
