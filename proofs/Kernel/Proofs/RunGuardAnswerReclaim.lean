import Kernel.Proofs.RunGuardAnswerDescent
import Kernel.Proofs.RoleLoaderCleanupKeep
import Kernel.Proofs.NicAdminCleanupTables
import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.RunServiceCleanupLogged
import Kernel.Proofs.RunGuardAnswerOrphanPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (UserResources)
open SlotModel (KernelChecked)
open SlotModel.FaultDispatch (ExitStack CleanupStep)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (OrphanEntry)
open SlotModel.Schedule (resourceCleanup resourceKernel)
open Schedule (Logged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z u d : PlatformState} {i : Fin 16} {ret : Addr}
  {k l cost t n m : Nat}

theorem RejectedPick.afterResources (h : RejectedPick w e sig b i ret k x cost m d)
    (hb : Booted pin w e b) (res : UserResources w x) : UserResources w d := by
  obtain ⟨_,_,z,_,u,orphan,scan,_,tail,_,mem,pop,_⟩ := h.history
  obtain ⟨_,_,_,_,ex,_,_,path,_,entry,_⟩ := orphan.history
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have a := resourceKernel hb.1 res.io res.dma ex.history
  have r := resourceCleanup hb.1 a.1 a.2 path
  have back := resourceKernel hb.1 r.1 r.2 (scan.trans tail)
  have tables := CleanupTables.orphanReturn (z := z) (u := u) mem pop h.ready
    (CleanupTables.orphanEntry stack entry (CleanupTables.reject ex res.tables))
  have keep := ((CleanupKeep.reject ex).trans (CleanupKeep.release stack entry)).trans
    (CleanupKeep.orphan (z := z) (u := u) (d := d) mem pop)
  obtain ⟨root,cwd⟩ := CleanupKeep.transfer (x := x) (d := d) res.root res.cwd keep h.survivors
  refine ⟨tables,back.1,root,back.2,cwd,?_⟩
  intro v live
  obtain ⟨ne,prior⟩ := (h.survivors v).mp live
  exact (res.brk v prior).frame (keep.mono fun _ hp => .inr ⟨v,ne,.inr hp⟩)

theorem RejectedPick.descriptors (h : RejectedPick w e sig b i ret k x cost m d) :
    UserRun.TableFrame x d := by
  obtain ⟨_,_,_,_,_,orphan,scan,_,tail,_⟩ := h.history
  obtain ⟨_,_,_,_,ex,_,_,path,_⟩ := orphan.history
  exact ((UserRun.TableFrame.block ex.history).trans (CleanupStep.tables path)).trans
    (UserRun.TableFrame.block (scan.trans tail))

theorem AnswerRestore.afterDevice {code : BitVec 32} (p : AnswerRestore w e sig b i ret k x)
    (exit : Span e sig (Logged e sig (KernelChecked w e sig)) k x l y)
    (ex : RejectedExit w e sig b i ret k x l y)
    (path : Span e sig (fun r a c o => CleanupStep w e sig r a c o ∧
      RunService.FlagSkip e sig r a c o) l y t z)
    (entry : OrphanEntry w e i 0x123ff00 0x200dc1 y z)
    (scan : Span e sig (Log.Step w e sig) t z n u)
    (tail : Span e sig (Logged e sig (KernelChecked w e sig)) n u m d)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (pop : Frame Inputs u.cpu.external d.cpu.external) :
    Assembly.Device w e sig b m d := by
  have cov := (p.edges.traced (b₀ := b) rfl covered_zero).1
  exact (p.common.device.rejectLogged p.boot cov p.registered exit ex.driver path entry
    (scan.map fun _ _ _ _ _ step => ⟨step.1.kernel,.ofSafe step.1.safe⟩) tail mem pop).1

theorem RejectedPick.reclaimed (h : RejectedPick w e sig b i ret k x cost m d)
    (p : AnswerRestore w e sig b i ret k x)
    (data : SlotModel.DataKept x d) (sys : UserState.System d.cpu)
    (off : d.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (res : UserResources w d) (dev : Assembly.Device w e sig b m d)
    (roles : ProcessRun.Roles (traceWith e sig b) m)
    (channels : ∃ owner, FsRun.Channels (traceWith e sig b) m owner)
    (fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) m) :
    Reclaimed w e sig b i ret k x cost m d :=
  ⟨h,data,sys,off,⟨roles,channels,res.tables.files,res.tables.balanced,res.tables.ends,
    p.common.tables.trans h.descriptors,h.memory,dev,fixed⟩,res⟩

end Kernel.Proofs.Direct.RunGuardCold
