import Kernel.Proofs.ChildDataWide
import Kernel.Proofs.ChildRowWrite
import Kernel.Proofs.ProcessPipeVectorPark
import Kernel.Proofs.ProcessPipeCallPark
import Kernel.Proofs.ProcessFilesWriteResult
import Kernel.Proofs.AssemblyPipeEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildData.Wide
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.VectorIO (SegCheck)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x : PlatformState} {j n k : Nat} {i : Fin 16} {ip sp ret : Addr}

private theorem segment {t : Nat} {y z : PlatformState} {o : StepObs}
    (h : Checks w e sig j a i sp ret t y z o) :
    SegCheck w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w) j a t y z o :=
  h.1.1.1

private theorem pairedWrite {m : Nat} {R : Resume.Post} (base : PlatformState)
    (path : Resume.PlanCost e sig (Checks w e sig j a i sp ret) m j a R)
    (hm : restricted w a.cpu.external) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (hw : valid w) :
    Resume.PlanCost e sig (fun t y z o => Checks w e sig j a i sp ret t y z o ∧
      RunGuardCold.StrongParkTick w e sig base t y z o) m j a R := by
  have carry := costCarry (X := fun t u _ _ => ReadsAt e sig t u)
    (H := fun _ u => u.cpu.CR3 = c6iMetalLayout.slotPml4 i) path root (by
      intro t y z obs _ hit cr
      have code := segment hit
      refine ⟨?_,code.control.1.kept.root.trans cr⟩
      by_cases service : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise y (sig t)).root,cr,Direct.Schedule.active_slot] at active
        exact (Option.some.inj active).symm.trans service
      exact code.check.1.2 service)
  have pair := PipeEffects.pairedRows (J := SlotModel.HighCopy.PoolLog w)
    base carry (fun hit =>
      ⟨⟨(segment hit.1).control,(segment hit.1).check.1.1,fun _ => hit.2⟩,(segment hit.1).skip⟩)
    hm hw (fun _ _ hp => PoolLog.not_dma hp) (fun _ _ hp => PoolLog.not_nic hw hp)
  exact (pair.map fun _ _ _ _ _ hit => ⟨hit.1.1,hit.2⟩).weaken fun out => out.1.2.2.1

theorem wideFresh (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (arrived : ProcessFiles.Arrived w e sig b k i ip 1 j a) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (Checks w e sig j a i 0x123feb0 0x200cae) m j a
      (fun l c => RunGuardCold.Fresh.Replied w e sig b k i ip l c ∧
        SlotModel.HighCert.TrapResult (fun _ => False) w e a
          (DwordCompare.Write.RawPost w (view a) i 0x123feb0 0x200cae) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨ready,seg,wsrc,code⟩ :=
    RunGuardCold.Fresh.writeEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨m,pos,plan⟩ := handlerRows (@ChildRow.LocalRowEdge.write _) (sig := sig) (j := j)
    call.env ready.world wsrc ready seg code
  have checked := pairedWrite b plan hm (kp.root.trans src.selected.root) ready.world
  refine ⟨m,pos,(checked.history.map (Q := Checks w e sig j a i 0x123feb0 0x200cae)
    (fun _ _ _ _ _ hit => hit.1)).weaken ?_⟩
  rintro l c ⟨path,_,res,cc⟩
  exact ⟨RunGuardCold.Fresh.finishOf ent.src call pre src hist rd kc kp dk fresh hd mt
    (path.map fun _ _ _ _ _ s => .inr (.inr s.2))
    (path.map fun _ _ _ _ _ s => (segment s.1).control.1)
    (RunGuardCold.mxcsrSpan path fun hit => (segment hit.1).check.1.1.2)
    res (fun _ out => RunGuardCold.Fresh.writeDone rfl wsrc out) cc,res,cc⟩

end Kernel.Proofs.Direct.ChildData.Wide
