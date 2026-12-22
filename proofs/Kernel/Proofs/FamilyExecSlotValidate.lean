import Kernel.Proofs.FamilyExecSlotValidateRun
import Kernel.Proofs.FamilyExecSlotVisit
import Kernel.Proofs.RoleLoaderValidatePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat} {i : Fin 16} {z : View} {rs : Direct.ProcessRun.Regs} {m : Ram}

theorem validatePhysS (sel : Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view b))
    (fr : Frame (Resume.StableByte w) z.ram b.cpu.external)
    (at' : SlotModel.ProcessRun.ExecPre.AtValidate rs m n z)
    (src : ∀ y : View, y.ram = z.ram → SlotModel.FsRun.Read.Source w y n)
    (size : elfSrcSize z.ram 0x123fec0 = KernelObjects.Ramfs.inoSize z.ram n) :
    Resume.PlanCost e sig (Assembly.Slice.SlotTameS i SlotModel.HighCert.physKeep w e sig)
      (ProcRecovery.Validate.validateCost z n) k b (fun _ c =>
        HighCert.KernelResult (fun _ => False) w e b (ProcRecovery.Validate.ExecReturned rs z) c ∧
        Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external) := by
  have start := HighCert.Ready.ofImage sel.ready sel.image dma
  have kf := ProcRecovery.Load.mapPhys_fit i
  have back : Direct.Present z.ram := fun p hp => by
    rw [← mt.mem p (Direct.HighCert.Support.inputs _ hp)]; exact sel.ready.present p hp
  have proof := ProcRecovery.Validate.validateExecS (K := SlotModel.HighCert.physKeep)
    (D := fun _ => False) (i := i) sel.ready.world kf.stack
    (fun _ hk => SlotModel.HighCert.physKeep_off_elf hk) at' src size back
  have plan := HighCert.ATrackS.follow (i := k) (sig := sig) proof
    (UserCopy.Bulk.slotStores.protects sel.ready.world true i) (kernelHandler he) start sel.kernel
    mt fr (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩
    (fun st q v mem hq => kf.nmi q hq (ProcessRun.Family.pauseStores st q v mem))
  refine plan.history.weaken ?_
  rintro l c ⟨span,_,_,out⟩
  have checked := span.map (Q := HighCert.KernelSecure (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ hit =>
      let old := Assembly.Slice.SlotTameS.old hit
      ⟨old.1.1,old.1.2.1.1.1⟩
  obtain ⟨ready,state,keep,data,y,post,my,last⟩ := out
  have image : UserState.Image c.cpu.external := by
    apply ready.toReady.image sel.image
    intro p hp
    have stable := Direct.Inputs.stable sel.ready.world (Direct.Inputs.tables hp)
    have kept : ProcRecovery.Validate.ExecKeep p := by
      left
      unfold SlotModel.ProcessRun.ExecPre.ExecPreScratch Window
      unfold BootPT.area at hp
      omega
    exact (last p stable).trans ((post.frame p kept).trans (fr p stable).symm)
  exact ⟨⟨ready,state,keep,data,y,post,my,last⟩,
    HighCert.KernelSecure.selected checked sel ready.toReady state keep data image,ready.aperture⟩

end Kernel.Proofs.Direct.SlotModel.Selected
