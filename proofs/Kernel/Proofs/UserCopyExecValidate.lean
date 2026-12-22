import Kernel.Proofs.UserCopyExecSegment
import Kernel.Proofs.UserCopyExecTrack

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.CopyTrack [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof => Kernel.Proofs.Direct.CopyGuard.Fs.Proof
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed.validateOk
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed.validateFailK

fs_handler [
  Kernel.Proofs.Direct.SlotModel.HighCert.segStageS => Kernel.Proofs.Direct.SlotModel.HighCert.segStageU
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.runValidateS

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (execStack)
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.ElfLoader (elfSrcSize)
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k n : Nat} {i : Fin 16} {u z : View} {m : Ram}

theorem runValidateU (mem : restricted w c.cpu.external) (he : EnvValid c6iMetalLayout e)
    (route : ExecRoute i (view a) u) (slot : i ≠ 0) (sel : Selected w e i c)
    (back : FlowCert.DmaBacked c.cpu.external)
    (mt : Direct.Matches z (view c)) (stable : Frame (Resume.StableByte w) z.ram c.cpu.external)
    (small : n < 256) (other : n ≠ 2) (h : AtValidate u.regs m n z)
    (args : ExecArgs m) (fr : Frame PreKept (execStack u.regs u.ram) m)
    (src : ∀ y : View, y.ram = z.ram → SlotModel.FsRun.Read.Source w y n)
    (size : elfSrcSize z.ram 0x123fec0 = inoSize z.ram n) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (PreCheckS i w e sig)
      (ProcRecovery.Validate.validateCost z n + 3) k c (PreDecision w e i u) :=
  Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.runValidateS
    mem he route slot sel back mt stable small other h args fr src size

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
