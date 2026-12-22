import Kernel.Proofs.ProcessOutVectorReply
import Kernel.Proofs.ProcessOutsideHandler
import Kernel.Proofs.VisitWriteFreshStore
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Park
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (stateCell)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

structure Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  raw : RunGuardCold.Blocked.Tick w e sig k a c o
  other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  words : Frame FsRun.Metadata a.cpu.external c.cpu.external
  rows : SlotModel.SysTransition.NoRowChange a c
  change : Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external ∨
    ∃ i, SlotModel.Schedule.stateWord a.cpu.external i = 1 ∧ ProcessRun.ProcStore a c i 688 2#32

omit [Kernel.Proofs.NetworkConfig] in
theorem input (p : Addr) (h : FsRun.Metadata p) : Inputs p :=
  FsRun.Records.input (FsRun.TableBytes.records (.inl h))

omit [Kernel.Proofs.NetworkConfig] in
theorem state (i : Fin 16) (m : Ram) :
    Frame FsRun.Metadata m (memStore m (stateCell i) 2#32) := by
  have := SlotModel.SysTransition.state_nat i
  have := i.isLt
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro p hp lo hi
  unfold FsRun.Metadata Window at hp
  omega

copy_replay Kernel.Proofs.OutsidePark [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Words =>
    Kernel.Proofs.Direct.FsRun.Metadata,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Words.input =>
    Kernel.Proofs.Direct.ProcessOutside.Park.input,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.storeWords =>
    Kernel.Proofs.Direct.ProcessOutside.Park.state,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.BlockTick =>
    Kernel.Proofs.Direct.ProcessOutside.Park.Tick,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.BlockTick.mk =>
    Kernel.Proofs.Direct.ProcessOutside.Park.Tick.mk,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.BlockTick.raw =>
    Kernel.Proofs.Direct.ProcessOutside.Park.Tick.raw
] in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite.blockPlan

end Kernel.Proofs.Direct.ProcessOutside.Park
