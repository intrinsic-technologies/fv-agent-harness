import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.PrepCleanupOrphan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr lm)
open Kernel.Proofs.Direct.UserMap (cr3Addr)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources CleanupStep cleanupCost)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (AtCleanup releaseCost releasedRam)
open FsRecovery.Close (ReleaseP UsedAt Retains)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {model b c : PlatformState} {s i : Fin 16} {ad ret : Addr}

theorem ProcessRun.releaseTyped (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200f70) (sp : b.cpu.GPR[4] = ad+40#64)
    (arg : b.cpu.GPR[7] = entryAddr i) (ha : ExitStack ad)
    (fetch : memLoad b.cpu.external (ad+40) 64 = ret) (r : Resources i b.cpu.external)
    (cur : ramReadU32 b.cpu.external lm.currentSlotAddr = s.val.toUInt32) :
    Resume.PlanCost e sig (FaultDispatch.AvoidTrap.Step
      (ReleaseP (UsedAt (releasedRam (view b) i ad))) w e sig) (releaseCost (view b) i ad) k b
      (fun j c => ReleaseVisit w e sig s i ad ret k b j c ∧
        Retains b.cpu.external c.cpu.external ∧
        Span e sig (FaultDispatch.AvoidTrap.Step
          (ReleaseP (UsedAt (releasedRam (view b) i ad))) w e sig) k b j c ∧
        ∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view b) i ad) q) := by
  have cert := ProcessRun.exitReleaseAvoid (x := view b) (U := UsedAt (releasedRam (view b) i ad))
    pc sp arg ha fetch r (fun _ h => h)
  have plan := FaultDispatch.AvoidTrap.selected (k := k) (sig := sig)
    (fun _ hp => FsRecovery.Close.ReleaseP.input hp) sel he cert (.refl _) fun _ done => done.tables ha
  apply plan.history.weaken
  rintro _ c ⟨history,lo,sc,keep,data,cache,y,hy,mt⟩
  have out := AtCleanup.of_match sc keep data cache ha r.paging hy mt.ordinary
  have frame : Frame Inputs y.ram c.cpu.external := mt.ordinary.mem
  refine ⟨⟨history.map (fun _ _ _ _ _ hit => .trap hit.1.1.1),lo,out,out.current cur⟩,
    (hy.retains ha).trans (Retains.ofFiles
      (frame.mono fun _ hp => Registry.PC.Journal.kept_input (.inr hp))),history,?_⟩
  intro q used
  rw [← hy.releasedRam]
  exact FsRecovery.Close.NoAllocationOn.ofFrame (U := fun _ => True)
    (frame.mono fun _ hp => FsRecovery.Close.UsedBytes.input hp) q trivial used

namespace FaultDispatch.PrepCleanup

theorem cleanOrphan (h : ReleaseVisit w e sig i i ad ret k b j c)
    (he : EnvValid c6iMetalLayout e) (ha : ExitStack ad) (old : UserState.Image b.cpu.external)
    (field : memLoad c.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (CleanTick w e sig model) (cleanupCost b.cpu.external i i) j c
      (fun l d => Span e sig (CleanupStep w e sig) k b l d ∧ Span e sig (Tick w e sig) j c l d ∧
        j + cleanupCost b.cpu.external i i ≤ l ∧ ProcessRun.OrphanEntry w e i ad ret b d) := by
  have plan := richCleanupPlan (model := model) (k := j) (sig := sig) he h.entry.selected
    h.entry.pc h.entry.sp ha h.entry.regs.proc h.entry.regs.idx h.entry.paging h.current (fun _ => field)
  apply (plan.recount h.entry.cost).history.weaken
  rintro l d ⟨path,len,out⟩
  have reset := path.map (Q := CleanupStep w e sig) fun _ _ _ _ _ tick => tick.1.1
  exact ⟨h.steps.trans reset,path.map (fun _ _ _ _ _ tick => CleanTick.tick tick),
    len,h.entry.active ha old h.steps reset out⟩

end FaultDispatch.PrepCleanup

end Kernel.Proofs.Direct.SlotModel
