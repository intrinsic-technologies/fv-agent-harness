import Kernel.Proofs.ProcessFilesWriteLeafSelect
import Kernel.Proofs.ProcessPipeUnselectedContract

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
  {i : Fin 16} {sp ret : Addr} {u : Nat} {C : Prop} {f : Fin 32} {o : Fin 128}

private theorem boundedFileResult {x z : View} {Q : ProcessFiles.WriteLeaf.Report}
    (r : ProcessFiles.WriteLeaf.Result w x i sp ret o Q z) :
    z.regs[0].msb = false → z.regs[0].toNat ≤ 4096 := by
  cases r with
  | denied q => rw [q.ax]; decide
  | fault _ q => rw [q.out.ax]; decide
  | file out small _ _ _ _ =>
    rw [out.out.ax]
    rcases small with small | full
    · exact fun _ => small
    rw [full]
    decide

variable [Kernel.Proofs.NetworkConfig]

theorem regularWritePlan (he : EnvValid c6iMetalLayout e) (hw : valid w) (ci : C → i ≠ 0)
    (src : SlotModel.DwordCompare.Write.Source w i sp ret (view a))
    (fd : (view a).regs[6] = bump f.val)
    (slot : slotNumber a.cpu.external i f = o.val + 1)
    (kind : ofKind a.cpu.external o.val = 1 ∨ ofKind a.cpu.external o.val = 2)
    (ready : SlotModel.HighCert.Ready w e a) (seg : SlotModel.Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (ReadCheck C PhysKeep (handlerStores w i true) w e sig) m u a
      (fun r c => ScalarOutput w e a i true sp ret r c ∧ c.cpu.GPR[0] ≠ kBlock ∧
        (c.cpu.GPR[0].msb = false → c.cpu.GPR[0].toNat ≤ 4096)) := by
  obtain ⟨m,pos,track⟩ := ProcessFiles.WriteLeaf.selected (d := f) (o := o) hw ci src
    fd slot kind (ProcessFiles.WriteLeaf.countedBody hw C src o)
  have plan := followCodeXK (I := fun _ _ => True) (i := u)
    (ATrackC.trapCodeX (e := e) (sig := sig) track.original.toC)
    (SlotModel.Trap.handler (sig := sig) he) ready seg (.refl _) (.refl _)
    (SlotModel.HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => TameKcR.pause p fun _ hp => PhysKeep.nmi hp) kc
  refine ⟨m,pos,plan.weaken ?_⟩
  rintro r c ⟨⟨_,rd,sg,kp,dk,ca,bk,z,res,mt,fr⟩,code⟩
  refine ⟨⟨⟨rd,sg,kp,dk,ca,bk,z,res.raw,mt,fr⟩,code⟩,?_⟩
  change (view c).regs[0] ≠ kBlock ∧
    ((view c).regs[0].msb = false → (view c).regs[0].toNat ≤ 4096)
  rw [mt.regs]
  exact ⟨res.nonblock,boundedFileResult res⟩

end Kernel.Proofs.Direct.ProcessPipeCall
