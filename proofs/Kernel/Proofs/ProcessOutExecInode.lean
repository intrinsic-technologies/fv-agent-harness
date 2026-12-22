import Kernel.Proofs.ProcessOutExecInodeTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat} {i : Fin 16} {src info : Addr}

open ProcessOutside.Exec (BeforeMeta Cost)

theorem execCopyLog {t : Nat} {a d : PlatformState} {o : StepObs} (hw : valid w)
    (step : Assembly.Slice.SlotTameS i HighCert.execKeep w e sig t a d o)
    (before : a.cpu.RIP ≠ 0x200cae) :
    BeforeMeta (Assembly.Slice.SlotTameS i HighCert.physKeep w e sig) t a d o := by
  obtain ⟨⟨⟨tr,⟨⟨priv,avoid⟩,rest⟩,slot⟩,ctrl⟩,rx⟩ := step
  have narrow : HighCert.StoresAvoid HighCert.physKeep e sig t a :=
    fun p v mem h => avoid p v mem (.inl h)
  exact ⟨⟨⟨⟨⟨tr,⟨⟨priv,narrow⟩,rest⟩,slot⟩,ctrl⟩,rx⟩,execMapFrame hw tr avoid⟩,before⟩

theorem execInodeTame
    (sel : Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (h : ProcRecovery.Load.Caller i 0x123fe40 src info (view b))
    (rs : ∀ y : View, y.ram = b.cpu.external → SlotModel.FsRun.Read.Source w y n)
    (ino : memLoad b.cpu.external (src+4) 32 = BitVec.ofNat 32 n)
    (kind : elfSrcKind b.cpu.external src ≠ 0)
    (size : elfSrcSize b.cpu.external src = KernelObjects.Ramfs.inoSize b.cpu.external n ∨
      KernelObjects.Ramfs.inoSize b.cpu.external n = 0) :
    Cost e sig (Assembly.Slice.SlotTameS i HighCert.physKeep w e sig)
      (inodeLoadCostAfterValidation i (view b) n src info) k b
      (fun _ c => HighCert.KernelResult (fun _ => False) w e b (InodeLoadPost i info (view b)) c) := by
  have start := HighCert.Ready.ofImage sel.ready sel.image dma
  have kf := HighCert.execKeep_fit i
  have proof := Kernel.Proofs.ProcessOutExecTrack.Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.ProcRecovery.Load.inodeTrackS
    (D := fun _ => False) kf (fun map log => HighCert.FTrackExec.mapPagePhys sel.ready.world map log)
    sel.ready.world h rs ino kind size
  have run := HighCert.FileTrack.follow (i := k) (sig := sig) proof
    (UserCopy.Bulk.slotStores.protects sel.ready.world true i) (kernelHandler he) start sel.kernel
    (.refl _) (.refl _) (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩
    (fun st q v mem hq => kf.nmi q hq (ProcessRun.Family.pauseStores st q v mem))
  exact Resume.PlanCost.weaken (Resume.PlanCost.map run
    (Q := BeforeMeta (Assembly.Slice.SlotTameS i HighCert.physKeep w e sig))
    (fun _ _ _ _ _ step => execCopyLog sel.ready.world step.1 step.2)) (fun post => post.2)

end Kernel.Proofs.Direct.SlotModel.Selected

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm (PLogR)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
open Kernel.Proofs.Direct.SlotModel.Selected (inodeLoadCostAfterValidation)
open ProcessOutside.Exec (Cost costCarry)

theorem ExecLoadVisit.execInodeResult (v : ExecLoadVisit w e sig b k i j a n t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) :
    Cost e sig (ExecCopyTickS i w e sig) (inodeLoadCostAfterValidation i (view d) n 0x123fec0 0x123fea8)
      t d (fun l f => ExecLoaded w e sig b k i j a n l f ∧
        HighCert.KernelResult (fun _ => False) w e d (Selected.InodeLoadPost i 0x123fea8 (view d)) f) := by
  have path := Selected.execInodeTame (k := t) (sig := sig)
    v.selected hb.2.1 v.resources.dma
    v.caller v.readSource v.src.ino v.src.kind v.src.size
  have carried := costCarry
    (X := fun q z _ _ => BootPair.ModelReplay w e sig q z ∧ z.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    path ⟨v.toExecKernelVisit.availableFrom cut,v.selected.root⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.root.trans cur.2⟩)
  apply Cost.weaken (Cost.history (Cost.map carried (Q := ExecCopyTickS i w e sig) (fun _ _ _ _ _ h => h)))
  rintro l f ⟨span,lo,result,mem,root⟩
  have tame := span.map (Q := ExecElfTick i w e sig) fun _ _ _ _ _ h => ExecPhysElf.tame (ExecCopyTickS.old h).1
  exact ⟨ExecInodeReturn.loaded ⟨⟨t,d,v,tame,lo,result⟩,mem,root⟩ hb,result⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
