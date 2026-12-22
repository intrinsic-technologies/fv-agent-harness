import Kernel.Proofs.ProcessFileBytesStageFrame
import Kernel.Proofs.ProcessPipeVectorFileResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Vector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.VectorIO
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Prior := ProcessFiles.Prior (fun _ a c _ =>
  Frame FsRun.Metadata a.cpu.external c.cpu.external ∧
  Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external)

abbrev Track (w : InitialWorld) :=
  SlotModel.HighCert.FileTrack (fun _ => True) w False Staging.Keep NoDev (Staging.emptyLog w)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {j n : Nat} {a : PlatformState} {Q : View → Prop}

theorem tracked (he : EnvValid c6iMetalLayout e) (ready : SlotModel.HighCert.Ready w e a)
    (seg : SlotModel.Trap.Segments a) (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (cert : Track w n (view a) Q) :
    Resume.PlanCost e sig Prior n j a (fun _ c =>
      SlotModel.HighCert.TrapResult NoDev w e a Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  have plan := Staging.follow (sig := sig) (k := j) ready.world cert
    (SlotModel.Trap.handler he) ready seg (.refl _) (.refl _) kc
  exact Resume.PlanCost.map plan (Q := Prior) fun _ _ _ _ _ hit =>
    ⟨hit.1.2,hit.1.1.1.1.1.priv.1,hit.2⟩

theorem stack (he : EnvValid c6iMetalLayout e) (ready : SlotModel.HighCert.Ready w e a)
    (seg : SlotModel.Trap.Segments a) (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (cert : SlotModel.StackCopy.Files.SCertU n (view a) Q) :
    Resume.PlanCost e sig Prior n j a (fun _ c =>
      SlotModel.HighCert.TrapResult NoDev w e a Q c ∧ Direct.SysTransition.kernelCode c.cpu.CS) :=
  tracked he ready seg kc (SlotModel.HighCert.FileTrack.ofStack cert Staging.stack)

end Kernel.Proofs.Direct.ProcessFileBytes.Vector

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

copy_replay Kernel.Proofs.ProcessFileBytesVectorReplay [
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep => Kernel.Proofs.Direct.ProcessFileBytes.Staging.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.phys_kstack => Kernel.Proofs.Direct.ProcessFileBytes.Staging.stack,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.bounds => Kernel.Proofs.Direct.ProcessFileBytes.Staging.bounds,
  Kernel.Proofs.Direct.SlotModel.HighCopy.PoolLog => Kernel.Proofs.Direct.ProcessFileBytes.Staging.emptyLog,
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.Track => Kernel.Proofs.Direct.ProcessFileBytes.Vector.Track
] in
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.prologue

copy_replay Kernel.Proofs.ProcessFileBytesVectorReplay [
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.Prior => Kernel.Proofs.Direct.ProcessFileBytes.Vector.Prior,
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.stack => Kernel.Proofs.Direct.ProcessFileBytes.Vector.stack,
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.tracked => Kernel.Proofs.Direct.ProcessFileBytes.Vector.tracked,
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.Track => Kernel.Proofs.Direct.ProcessFileBytes.Vector.Track
] in
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.start
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.enter
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.exit
  Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.invalid
