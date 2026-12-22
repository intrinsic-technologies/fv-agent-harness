import Kernel.Proofs.AssemblyExecValidation
import Kernel.Proofs.UserCopyExecStable

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

copy_replay Kernel.Proofs.CopyTrack [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof => Kernel.Proofs.Direct.CopyGuard.Fs.Proof
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed.sourceCall

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem segStageU {n j : Nat} {z : View} {a : PlatformState} {i : Fin 16} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (proof : CopyGuard.Fs.Proof n z Q)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (ExecTickS w e sig) n j a (fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ y, Q y ∧ Direct.Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  refine ((SysTransition.Driver.Framed.followStableU (k := j) (sig := sig) he sel back proof mt
    stable).history.map (Q := ExecTickS w e sig) fun _ _ _ _ _ hit => Or.inl hit).weaken ?_
  rintro l c ⟨path,_,sel',_,_,_,y,hy,my,sy⟩
  exact ⟨sel',SysTransition.History.Step.dmaBacked (SysTransition.Driver.Framed.Step.path path) back,
    y,hy,my,sy⟩

theorem sourceStageU {i : Fin 16} {rs : Direct.ProcessRun.Regs} {j n : Nat} {a : PlatformState}
    {m : Ram} {z : View} (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (h : AtSource rs m z)
    (ino : memLoad m 0x123fedc 32 = BitVec.ofNat 32 n) (small : n < 256)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external) :
    CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (ExecTickS w e sig) 10 j a (fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ y, AtValidate rs m n y ∧ Direct.Matches y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) :=
  segStageU he sel back
    (Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed.sourceCall h ino small)
    mt stable

end Kernel.Proofs.Direct.SlotModel.HighCert
