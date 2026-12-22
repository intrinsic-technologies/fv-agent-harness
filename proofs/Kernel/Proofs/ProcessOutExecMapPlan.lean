import Kernel.Proofs.ProcessOutExecCost
import Kernel.Proofs.ProcessOutExecMapPage
import Kernel.Proofs.FamilyVmPhysMapVisit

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

open ProcessOutside.Exec (BeforeMeta Cost)

theorem execMapFrame {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (hw : valid w) (tr : HighCert.KernelTrace D J w e sig t a d o)
    (avoid : HighCert.StoresAvoid HighCert.execKeep e sig t a) :
    Frame Direct.FsRun.Metadata a.cpu.external d.cpu.external := by
  have away : SysTransition.StoresAvoid Direct.FsRun.Metadata e sig t a :=
    fun p v mem hp => avoid p v mem (.inr hp)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame tr.replays away
  refine fr.trans (device_frame_on tr.edge ret tr.trace.dma (SysTransition.trace_bar tr.trace) ?_)
  intro p hp
  have := HighCert.execKeep_tight (p := p) (.inr hp)
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem execMapLog (hw : valid w)
    (step : HighCert.TickS (s ≠ 0) HighCert.execKeep (fun _ => False) (mapJournal s va) w e sig t a d o)
    (before : ProcessFiles.Before a.cpu.RIP) :
    BeforeMeta (MapPhysLogS w e sig s va) t a d o := by
  obtain ⟨⟨⟨tr,⟨⟨priv,avoid⟩,rest⟩,slot⟩,ctrl⟩,rx⟩ := step
  have narrow : HighCert.StoresAvoid HighCert.physKeep e sig t a :=
    fun p v mem h => avoid p v mem (.inl h)
  exact ⟨⟨⟨⟨⟨tr,⟨⟨priv,narrow⟩,rest⟩,slot⟩,ctrl⟩,rx⟩,execMapFrame hw tr avoid⟩,before.2⟩

theorem execMapChecked (sel : Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external) (h : MapCaller s va sp ret (view b))
    (mem : restricted w b.cpu.external) :
    Cost e sig (MapPhysTickS w e sig model s va) (mapCost b.cpu.external s va) k b (fun l d =>
      Span e sig (MapPhysTickS w e sig model s va) k b l d ∧ k + mapCost b.cpu.external s va ≤ l ∧
      restricted w d.cpu.external ∧ d.cpu.CR3 = b.cpu.CR3 ∧ HighCert.Ready w e d ∧
      KernelState d ∧ Selected w e s d ∧ FlowCert.DmaBacked d.cpu.external ∧ Kept b d ∧
      DataKept b d ∧ LivePage w s va sp ret (view b) (view d)) := by
  have ready := HighCert.Ready.ofImage sel.ready sel.image dma
  have proof := HighCert.FTrackExec.mapPagePhys (D := fun _ => False) (J := mapJournal s va)
    ready.world h (fun _ j hj => ⟨j,hj,rfl,rfl⟩)
  have wide := HighCert.FTrackExec.followBefore (i := k) (sig := sig) proof (h.small.protects s ready.world)
    (kernelHandler he) ready sel.kernel (.refl _) (.refl _)
    (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩
    (fun step q v mem kept => (HighCert.execKeep_fit s).nmi q kept (ProcessRun.Family.pauseStores step q v mem))
  have plan := Resume.PlanCost.map wide (Q := BeforeMeta (MapPhysLogS w e sig s va))
    fun _ _ _ _ _ hit => execMapLog ready.world hit.1 hit.2
  have carried := ProcessOutside.Exec.costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    plan ⟨mem,sel.root⟩ (by
      intro t a d o _ chk cur
      have lg : MapPhysLog w e sig s va t a d o := MapPhysLogS.log chk
      exact ⟨⟨lg.1.1.modelReplay cur.1,map_reads (MapPhysLog.toStep lg) cur.2⟩,
        lg.1.1.retain cur.1,lg.1.1.root.trans cur.2⟩)
  have rich := Cost.map carried fun _ _ _ _ _ hit =>
    MapPhysTickS.ofLog (model := model) hit.1 hit.2.1 hit.2.2
  refine Cost.weaken (Cost.history rich) ?_
  rintro l d ⟨span,lo,⟨⟨_,keep⟩,rd,st,kd,dd,y,post,rel,stable⟩,res,root⟩
  have live : LivePage w s va sp ret (view b) (view d) :=
    post.actual h.small rel stable keep rd.tables.installed
  exact ⟨span,lo,res,root.trans sel.root.symm,rd,st,sel.after_map h rd.toReady st kd dd live,
    rd.aperture,kd,dd,live⟩

end Kernel.Proofs.Direct.SlotModel.Selected
