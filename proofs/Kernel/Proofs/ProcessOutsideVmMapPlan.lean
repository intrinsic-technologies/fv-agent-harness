import Kernel.Proofs.ProcessOutsideVmMap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserMap (MapCaller LivePage frameBase pte mapCost mapJournal dir idx)
open Kernel.Proofs.Direct.UserAlloc (cursor2M)
open Kernel.Proofs.Direct.UserImage (hugePages)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall mapHugeCost mapHugeJournal HugeLive hugeBase)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b : PlatformState} {s : Fin 16} {va sp ret : Addr} {i : Nat} {m : Ram}

open ProcessOutside (WithMetadata)

abbrev vmPage (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (s : Fin 16) (va : Addr) :=
  WithMetadata (MapPhysTickS w e sig base s va)

abbrev vmHuge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (s : Fin 16) (i : Nat) (m : Ram) :=
  WithMetadata (MapHugePhysTickS w e sig base s i m)

theorem vmPagePlan (sel : Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external) (h : MapCaller s va sp ret (view b))
    (mem : restricted w b.cpu.external) :
    Resume.PlanCost e sig (vmPage w e sig model s va) (mapCost b.cpu.external s va) k b (fun l d =>
      Span e sig (vmPage w e sig model s va) k b l d ∧ k + mapCost b.cpu.external s va ≤ l ∧
      restricted w d.cpu.external ∧ d.cpu.CR3 = b.cpu.CR3 ∧ HighCert.Ready w e d ∧
      KernelState d ∧ Selected w e s d ∧ FlowCert.DmaBacked d.cpu.external ∧ Kept b d ∧
      DataKept b d ∧ LivePage w s va sp ret (view b) (view d)) := by
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  have proof := Kernel.Proofs.OutsideVMMap.Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapPagePhys (D := fun _ => False) (J := mapJournal s va)
    ready.world h (fun _ j hj => ⟨j,hj,rfl,rfl⟩)
  have wide := HighCert.FTrackLS.follow (i := k) (sig := sig) proof (h.small.protects s ready.world)
    (kernelHandler he) ready sel.kernel (.refl _) (.refl _)
    (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun step p v mem hp =>
      (HighCert.execKeep_fit s).nmi p hp (ProcessRun.Family.pauseStores step p v mem))
  have plan := Resume.PlanCost.map wide (Q := WithMetadata (MapPhysLogS w e sig s va))
    fun _ _ _ _ _ hit => ProcessOutside.VmProof.mapFrame ready.world hit
  have carried := SysTransition.costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    plan ⟨mem,sel.root⟩ (by
      intro t a d o _ chk cur
      have lg : MapPhysLog w e sig s va t a d o := MapPhysLogS.log chk.1
      exact ⟨⟨lg.1.1.modelReplay cur.1,map_reads (MapPhysLog.toStep lg) cur.2⟩,
        lg.1.1.retain cur.1,lg.1.1.root.trans cur.2⟩)
  have rich := carried.map (Q := vmPage w e sig model s va) fun _ _ _ _ _ hit =>
    ⟨MapPhysTickS.ofLog (model := model) hit.1.1 hit.2.1 hit.2.2,hit.1.2⟩
  refine rich.history.weaken ?_
  rintro l d ⟨span,lo,⟨⟨_,keep⟩,rd,st,kd,dd,y,post,rel,stable⟩,res,root⟩
  have live : LivePage w s va sp ret (view b) (view d) :=
    post.actual h.small rel stable keep rd.tables.installed
  exact ⟨span,lo,res,root.trans sel.root.symm,rd,st,sel.after_map h rd.toReady st kd dd live,
    rd.aperture,kd,dd,live⟩

theorem vmHugePlan (sel : Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external) (h : MappedCall s ret (view b))
    (ip : b.cpu.RIP = 0x207930) (va : b.cpu.GPR[6] = cursor2M i) (hi : i < hugePages s)
    (mem : restricted w b.cpu.external) :
    Resume.PlanCost e sig (vmHuge w e sig model s i b.cpu.external)
      (mapHugeCost s i b.cpu.external) k b (fun l d =>
      Span e sig (vmHuge w e sig model s i b.cpu.external) k b l d ∧
      k + mapHugeCost s i b.cpu.external ≤ l ∧
      restricted w d.cpu.external ∧ d.cpu.CR3 = b.cpu.CR3 ∧ HighCert.Ready w e d ∧
      KernelState d ∧ Selected w e s d ∧ FlowCert.DmaBacked d.cpu.external ∧ Kept b d ∧
      DataKept b d ∧ HugeLive w s i ret (view b) (view d)) := by
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  have proof := Kernel.Proofs.OutsideVMMap.Kernel.Proofs.Direct.SlotModel.HighCert.FTrackLS.mapHugePhys (D := fun _ => False)
    (J := mapHugeJournal s i b.cpu.external) ready.world h ip va hi sel.image (sel.memory.slots s)
    (fun hole t ht => ⟨hole,t,ht,rfl,rfl⟩)
  have wide := HighCert.FTrackLS.follow (i := k) (sig := sig) proof
    (Kernel.Proofs.Direct.SlotModel.UserImage.mapHugeJournal.protects ready.world hi _)
    (kernelHandler he) ready sel.kernel (.refl _) (.refl _)
    (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun step p v mem hp =>
      (HighCert.execKeep_fit s).nmi p hp (ProcessRun.Family.pauseStores step p v mem))
  have plan := Resume.PlanCost.map wide (Q := WithMetadata (MapHugePhysLogS w e sig s i b.cpu.external))
    fun _ _ _ _ _ hit => ProcessOutside.VmProof.mapFrame ready.world hit
  have carried := SysTransition.costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    plan ⟨mem,sel.root⟩ (by
      intro t a d o _ chk cur
      have lg : MapHugePhysLog w e sig s i b.cpu.external t a d o := MapHugePhysLogS.log chk.1
      exact ⟨⟨lg.1.1.modelReplay cur.1,hugeReadsPhys lg cur.2⟩,
        lg.1.1.retain cur.1,lg.1.1.root.trans cur.2⟩)
  have rich := carried.map (Q := vmHuge w e sig model s i b.cpu.external) fun _ _ _ _ _ hit =>
    ⟨MapHugePhysTickS.ofLog (model := model) hit.1.1 hi hit.2.1 hit.2.2,hit.1.2⟩
  refine rich.history.weaken ?_
  rintro l d ⟨span,lo,⟨⟨_,keep⟩,rd,st,kd,dd,y,q,rel,fr⟩,res,root⟩
  have post := q.actual sel.ready.world hi rel fr
  have path : Span e sig (HighCert.KernelSecure (fun _ => False) (mapHugeJournal s i b.cpu.external)
      w e sig) k b l d :=
    span.map fun _ _ _ _ _ c => ⟨c.1.phys.1.1.1,c.1.phys.1.1.2.1.1.1⟩
  exact ⟨span,lo,res,root.trans sel.root.symm,rd,st,
    sel.after_huge path rd.toReady st kd dd keep post,rd.aperture,kd,dd,post⟩

end Kernel.Proofs.Direct.SlotModel.Selected
