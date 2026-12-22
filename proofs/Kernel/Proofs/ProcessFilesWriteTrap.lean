import Kernel.Proofs.ProcessFilesTrap
import Kernel.Proofs.ProcessFilesWriteCountSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Files
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a : PlatformState} {ret s : Addr} {k j : Nat} {i : Fin 16}

theorem writeTrapPlan
    {C : Prop} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost ProcessFiles.Ordinary.test e sig (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (TameKcS C (NonRow PhysKeep) (fun _ => False) (HighCopy.PoolLog w) w e sig))) n k a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := Kernel.Proofs.FileReplay.Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.countedS (C := C) hw Ci src
  exact ⟨n,pos,(followCodeUK (i := k) (fileTrapCode (e := e) (sig := sig) (HighCert.FileTrack.weaken t fun _ q => DwordCompare.Write.Counted.raw q)) (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p fun _ hp => PhysKeep.nmi hp.1) kc).weaken fun h => ⟨h.1.2,h.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Files
