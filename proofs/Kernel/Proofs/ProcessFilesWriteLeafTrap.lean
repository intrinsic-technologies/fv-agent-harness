import Kernel.Proofs.ProcessFilesTrap
import Kernel.Proofs.ProcessFilesWriteLeafSelect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Files
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open ProcessFiles.WriteLeaf (Body Result Report selected)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a : PlatformState} {ret s : Addr} {k : Nat} {i : Fin 16} {d : Fin 32}
  {o : Fin 128} {Q : Report}

theorem selectedWriteTrapPlan (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (fd : (view a).regs[6] = bump d.val) (slot : slotNumber a.cpu.external i d = o.val+1)
    (kind : ofKind a.cpu.external o.val = 1 ∨ ofKind a.cpu.external o.val = 2)
    (body : Body w C i s ret (view a) o Q) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost ProcessFiles.Ordinary.test e sig
      (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (TameKcS C PhysKeep (fun _ => False) (HighCopy.PoolLog w) w e sig))) n k a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a
        (Result w (view a) i s ret o Q) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := selected hw Ci src fd slot kind body
  exact ⟨n,pos,(followCodeUK (i := k) (fileTrapCode (e := e) (sig := sig) t) (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p fun _ hp => PhysKeep.nmi hp) kc).weaken fun h => ⟨h.1.2,h.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Files
