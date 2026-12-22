import Kernel.Proofs.FamilyVmPhysMapSteps
import Kernel.Proofs.FamilyVmPhysMapHuge
import Kernel.Proofs.FamilyVmMapLoggedVm
import Kernel.Proofs.FamilyVmMapLoggedHugeVm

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
  {t : Nat} {a d : PlatformState} {o : StepObs}

abbrev MapPhysLogS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (s : Fin 16)
    (va : Addr) : Check :=
  HighCert.TickS (s ≠ 0) HighCert.physKeep (fun _ => False) (mapJournal s va) w e sig

abbrev MapHugePhysLogS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (s : Fin 16)
    (i : Nat) (m : Ram) : Check :=
  HighCert.TickS (s ≠ 0) HighCert.physKeep (fun _ => False) (mapHugeJournal s i m) w e sig

theorem MapPhysLogS.log (chk : MapPhysLogS w e sig s va t a d o) : MapPhysLog w e sig s va t a d o :=
  ⟨⟨chk.1.1.1,chk.1.1.2.1⟩,chk.1.2⟩

theorem MapHugePhysLogS.log (chk : MapHugePhysLogS w e sig s i m t a d o) :
    MapHugePhysLog w e sig s i m t a d o :=
  ⟨⟨chk.1.1.1,chk.1.1.2.1⟩,chk.1.2⟩

def MapPhysTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (base : PlatformState)
    (s : Fin 16) (va : Addr) : Check := fun t a d o =>
  MapPhysLogS w e sig s va t a d o ∧ BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a ∧
    CheckedTick w e sig base t a d o ∧ StrongTick w e sig base t a d o ∧
    SysTransition.StoresAvoid SysTransition.ParkKeep e sig t a ∧
    NicExec.SafeJournal (storesAt e (raiseSignal (sig t) a))

def MapHugePhysTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (s : Fin 16) (i : Nat) (m : Ram) : Check := fun t a d o =>
  MapHugePhysLogS w e sig s i m t a d o ∧ BootPair.ModelReplay w e sig t a ∧
    SysTransition.ReadsAt e sig t a ∧
    CheckedTick w e sig base t a d o ∧ StrongTick w e sig base t a d o ∧
    SysTransition.StoresAvoid SysTransition.ParkKeep e sig t a ∧
    NicExec.SafeJournal (storesAt e (raiseSignal (sig t) a)) ∧ i < hugePages s

theorem MapPhysTickS.phys (h : MapPhysTickS w e sig model s va t a d o) :
    MapPhysTick w e sig model s va t a d o :=
  ⟨h.1.log,h.2⟩

theorem MapHugePhysTickS.phys (h : MapHugePhysTickS w e sig model s i m t a d o) :
    MapHugePhysTick w e sig model s i m t a d o :=
  ⟨h.1.log,h.2⟩

theorem MapPhysTickS.ofLog (chk : MapPhysLogS w e sig s va t a d o)
    (rep : BootPair.ModelReplay w e sig t a) (reads : SysTransition.ReadsAt e sig t a) :
    MapPhysTickS w e sig model s va t a d o :=
  ⟨chk,(MapPhysTick.ofLog (model := model) chk.log rep reads).2⟩

theorem MapHugePhysTickS.ofLog (chk : MapHugePhysLogS w e sig s i m t a d o) (hi : i < hugePages s)
    (rep : BootPair.ModelReplay w e sig t a) (reads : SysTransition.ReadsAt e sig t a) :
    MapHugePhysTickS w e sig model s i m t a d o :=
  ⟨chk,(MapHugePhysTick.ofLog (model := model) chk.log hi rep reads).2⟩

theorem MapPhysTick.tame (h : MapPhysTick w e sig model s va t a d o) :
    MapTameTick w e sig model s va t a d o := by
  refine ⟨⟨⟨h.1.1.1,⟨h.1.1.2.1.1,?_⟩,h.1.1.2.2⟩,h.1.2⟩,h.2⟩
  intro q v mem kept
  exact h.1.1.2.1.2 q v mem (kept.imp_left fun hp => .inl (.inl hp))

theorem mapCheckedPhysS (sel : Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external) (h : MapCaller s va sp ret (view b))
    (mem : restricted w b.cpu.external) :
    Resume.PlanCost e sig (MapPhysTickS w e sig model s va) (mapCost b.cpu.external s va) k b (fun l d =>
      Span e sig (MapPhysTickS w e sig model s va) k b l d ∧ k + mapCost b.cpu.external s va ≤ l ∧
      restricted w d.cpu.external ∧ d.cpu.CR3 = b.cpu.CR3 ∧ HighCert.Ready w e d ∧
      KernelState d ∧ Selected w e s d ∧ FlowCert.DmaBacked d.cpu.external ∧ Kept b d ∧
      DataKept b d ∧ LivePage w s va sp ret (view b) (view d)) := by
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  have proof := HighCert.FTrackLS.mapPagePhys (D := fun _ => False) (J := mapJournal s va)
    ready.world h (fun _ j hj => ⟨j,hj,rfl,rfl⟩)
  have plan := HighCert.FTrackLS.follow (i := k) (sig := sig) proof (h.small.protects s ready.world)
    (kernelHandler he) ready sel.kernel (.refl _) (.refl _)
    (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun q => physPauseAvoid q)
  have carried := SysTransition.costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    plan ⟨mem,sel.root⟩ (by
      intro t a d o _ chk cur
      have lg : MapPhysLog w e sig s va t a d o := MapPhysLogS.log chk
      exact ⟨⟨lg.1.1.modelReplay cur.1,map_reads (MapPhysLog.toStep lg) cur.2⟩,
        lg.1.1.retain cur.1,lg.1.1.root.trans cur.2⟩)
  have rich := carried.map fun _ _ _ _ _ hit =>
    MapPhysTickS.ofLog (model := model) hit.1 hit.2.1 hit.2.2
  refine rich.history.weaken ?_
  rintro l d ⟨span,lo,⟨⟨_,keep⟩,rd,st,kd,dd,y,post,rel,stable⟩,res,root⟩
  have live : LivePage w s va sp ret (view b) (view d) :=
    post.actual h.small rel stable keep rd.tables.installed
  exact ⟨span,lo,res,root.trans sel.root.symm,rd,st,sel.after_map h rd.toReady st kd dd live,
    rd.aperture,kd,dd,live⟩

theorem mapHugeCheckedPhysS (sel : Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external) (h : MappedCall s ret (view b))
    (ip : b.cpu.RIP = 0x207930) (va : b.cpu.GPR[6] = cursor2M i) (hi : i < hugePages s)
    (mem : restricted w b.cpu.external) :
    Resume.PlanCost e sig (MapHugePhysTickS w e sig model s i b.cpu.external)
      (mapHugeCost s i b.cpu.external) k b (fun l d =>
      Span e sig (MapHugePhysTickS w e sig model s i b.cpu.external) k b l d ∧
      k + mapHugeCost s i b.cpu.external ≤ l ∧
      restricted w d.cpu.external ∧ d.cpu.CR3 = b.cpu.CR3 ∧ HighCert.Ready w e d ∧
      KernelState d ∧ Selected w e s d ∧ FlowCert.DmaBacked d.cpu.external ∧ Kept b d ∧
      DataKept b d ∧ HugeLive w s i ret (view b) (view d)) := by
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  have proof := HighCert.FTrackLS.mapHugePhys (D := fun _ => False)
    (J := mapHugeJournal s i b.cpu.external) ready.world h ip va hi sel.image (sel.memory.slots s)
    (fun hole t ht => ⟨hole,t,ht,rfl,rfl⟩)
  have plan := HighCert.FTrackLS.follow (i := k) (sig := sig) proof
    (Kernel.Proofs.Direct.SlotModel.UserImage.mapHugeJournal.protects ready.world hi _)
    (kernelHandler he) ready sel.kernel (.refl _) (.refl _)
    (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun q => physPauseAvoid q)
  have carried := SysTransition.costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    plan ⟨mem,sel.root⟩ (by
      intro t a d o _ chk cur
      have lg : MapHugePhysLog w e sig s i b.cpu.external t a d o := MapHugePhysLogS.log chk
      exact ⟨⟨lg.1.1.modelReplay cur.1,hugeReadsPhys lg cur.2⟩,
        lg.1.1.retain cur.1,lg.1.1.root.trans cur.2⟩)
  have rich := carried.map fun _ _ _ _ _ hit =>
    MapHugePhysTickS.ofLog (model := model) hit.1 hi hit.2.1 hit.2.2
  refine rich.history.weaken ?_
  rintro l d ⟨span,lo,⟨⟨_,keep⟩,rd,st,kd,dd,y,q,rel,fr⟩,res,root⟩
  have post := q.actual sel.ready.world hi rel fr
  have path : Span e sig (HighCert.KernelSecure (fun _ => False) (mapHugeJournal s i b.cpu.external)
      w e sig) k b l d :=
    span.map fun _ _ _ _ _ c => ⟨c.phys.1.1.1,c.phys.1.1.2.1.1.1⟩
  exact ⟨span,lo,res,root.trans sel.root.symm,rd,st,
    sel.after_huge path rd.toReady st kd dd keep post,rd.aperture,kd,dd,post⟩

end Kernel.Proofs.Direct.SlotModel.Selected
