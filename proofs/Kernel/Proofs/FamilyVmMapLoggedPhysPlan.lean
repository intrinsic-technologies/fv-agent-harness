import Kernel.Proofs.FamilyVmMapLoggedPhys
import Kernel.Proofs.FamilyVmMapLoggedPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (MapCaller LivePage frameBase pte mapCost mapJournal dir idx)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b : PlatformState} {s : Fin 16} {va sp ret : Addr}
  {t : Nat} {a d : PlatformState} {o : StepObs}

abbrev MapPhysLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (s : Fin 16)
    (va : Addr) : Check :=
  NanoTime.Sys.WithControl (HighCert.KernelCode.Checked (fun _ => False) (mapJournal s va) w e sig
    (HighCert.LoggedCheck (s ≠ 0) HighCert.physKeep w e sig))

theorem MapPhysLog.toStep (chk : MapPhysLog w e sig s va t a d o) : MapStep w e sig s va t a d o :=
  ⟨⟨chk.1.1,chk.1.2.1.1⟩,chk.2⟩

theorem physPauseAvoid {i : Nat} {s z : PlatformState} {ob : StepObs}
    (h : HighCert.KernelPauseStep w e sig i s z ob) :
    HighCert.StoresAvoid HighCert.physKeep e sig i s :=
  fun q v mem hq => HighCert.physKeep_nmi hq (ProcessRun.Family.pauseStores h q v mem)

theorem physParkAvoid (chk : MapPhysLog w e sig s va t a d o) :
    SysTransition.StoresAvoid SysTransition.ParkKeep e sig t a :=
  fun q v mem hq => chk.1.2.1.2 q v mem (HighCert.physKeep_park hq)

omit [Kernel.Proofs.NetworkConfig] in
theorem physSafe {i : Nat} {s : PlatformState}
    (h : HighCert.StoresAvoid HighCert.physKeep e sig i s) :
    NicExec.SafeJournal (storesAt e (raiseSignal (sig i) s)) :=
  fun p v mem => ⟨fun mac => h p v mem (.inr (.inl mac)),fun flag => h p v mem (.inr (.inr flag))⟩

def MapPhysTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (base : PlatformState)
    (s : Fin 16) (va : Addr) : Check := fun t a d o =>
  MapPhysLog w e sig s va t a d o ∧ BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a ∧
    CheckedTick w e sig base t a d o ∧ StrongTick w e sig base t a d o ∧
    SysTransition.StoresAvoid SysTransition.ParkKeep e sig t a ∧
    NicExec.SafeJournal (storesAt e (raiseSignal (sig t) a))

theorem MapPhysTick.ofLog (chk : MapPhysLog w e sig s va t a d o)
    (rep : BootPair.ModelReplay w e sig t a) (reads : SysTransition.ReadsAt e sig t a) :
    MapPhysTick w e sig model s va t a d o :=
  ⟨chk,rep,reads,
    ⟨⟨chk.1.1.priv.1,chk.2,.live chk.1.2.1.1.1,rep,.inl chk.1.1.trace.quiet.2⟩,
      SysTransition.guard_at ⟨chk.1.1,chk.1.2.1.1.1⟩ reads⟩,
    StrongTick.secure ⟨chk.1.1,chk.1.2.1.1.1⟩ chk.2 rep reads
      (SysTransition.park_before (physParkAvoid chk) chk.1.1.replays) (fun _ _ no _ => no.elim),
    physParkAvoid chk,physSafe chk.1.2.1.2⟩

theorem mapCheckedPhys (sel : Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external) (h : MapCaller s va sp ret (view b))
    (mem : restricted w b.cpu.external) :
    Resume.PlanCost e sig (MapPhysTick w e sig model s va) (mapCost b.cpu.external s va) k b (fun l d =>
      Span e sig (MapPhysTick w e sig model s va) k b l d ∧ k + mapCost b.cpu.external s va ≤ l ∧
      restricted w d.cpu.external ∧ d.cpu.CR3 = b.cpu.CR3 ∧ HighCert.Ready w e d ∧
      KernelState d ∧ Selected w e s d ∧ FlowCert.DmaBacked d.cpu.external ∧ Kept b d ∧
      DataKept b d ∧ LivePage w s va sp ret (view b) (view d)) := by
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  have proof := HighCert.FTrackL.mapPagePhys (D := fun _ => False) (J := mapJournal s va)
    ready.world h (fun _ j hj => ⟨j,hj,rfl,rfl⟩)
  have plan := HighCert.FTrackL.follow (i := k) (sig := sig) proof (h.small.protects s ready.world)
    (kernelHandler he) ready sel.kernel (.refl _) (.refl _)
    (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun q => physPauseAvoid q)
  have carried := SysTransition.costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    plan ⟨mem,sel.root⟩ (by
      intro t a d o _ chk cur
      exact ⟨⟨chk.1.1.modelReplay cur.1,map_reads (MapPhysLog.toStep chk) cur.2⟩,
        chk.1.1.retain cur.1,chk.1.1.root.trans cur.2⟩)
  have rich := carried.map fun _ _ _ _ _ hit =>
    MapPhysTick.ofLog (model := model) hit.1 hit.2.1 hit.2.2
  refine rich.history.weaken ?_
  rintro l d ⟨span,lo,⟨⟨_,keep⟩,rd,st,kd,dd,y,post,rel,stable⟩,res,root⟩
  have live : LivePage w s va sp ret (view b) (view d) :=
    post.actual h.small rel stable keep rd.tables.installed
  exact ⟨span,lo,res,root.trans sel.root.symm,rd,st,sel.after_map h rd.toReady st kd dd live,
    rd.aperture,kd,dd,live⟩

end Kernel.Proofs.Direct.SlotModel.Selected
