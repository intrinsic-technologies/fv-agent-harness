import Kernel.Proofs.ChildDataReadPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildData.Measured
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.VectorIO (SegCheck)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.Direct.ProcessPipeVector.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x : PlatformState} {j n k : Nat} {i : Fin 16} {ip : Addr}

theorem answerPost {s ret : Addr} {c : PlatformState}
    (answer : SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (Answer i s ret (view a)) c) :
    SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (SysRead.Post i s ret (view a)) c := by
  obtain ⟨rd,seg,kp,dk,cache,back,y,out,mt,stable⟩ := answer
  exact ⟨rd,seg,kp,dk,cache,back,y,out.1,mt,stable⟩

private theorem segment {t : Nat} {y z : PlatformState} {o : StepObs}
    (h : Edges w e sig i j a t y z o) :
    SegCheck w e sig (i ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true i) j a t y z o :=
  h.1.1.1.1

private theorem pairedRead {m : Nat} {R : Resume.Post} (base : PlatformState)
    (path : Resume.PlanCost e sig (Edges w e sig i j a) m j a R)
    (hm : restricted w a.cpu.external) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (hw : valid w) :
    Resume.PlanCost e sig (fun t y z o => Edges w e sig i j a t y z o ∧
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
  have pair := PipeEffects.pairedRows (J := SlotModel.UserCopy.Bulk.slotStores true i)
    base carry (fun hit =>
      ⟨⟨(segment hit.1).control,(segment hit.1).check.1.1,fun _ => hit.2⟩,(segment hit.1).skip⟩)
    hm hw slotStores_dma (slotStores_nic hw)
  exact (pair.map fun _ _ _ _ _ hit => ⟨hit.1.1,hit.2⟩).weaken fun out => out.1.2.2.1

theorem wideFresh
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (arrived : ProcessFiles.Arrived w e sig b k i ip 0 j a) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (Edges w e sig i j a) m j a
      (fun l c => RunGuardCold.Fresh.Replied w e sig b k i ip l c ∧
        SlotModel.HighCert.TrapResult (fun _ => False) w e a
          (Answer i 0x123fee0 0x200cae (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨ready,seg,cr,stk,ctx,fs,arg,code,_⟩ :=
    RunGuardCold.Fresh.readEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨m,pos,plan⟩ := plan (sig := sig) (j := j)
    call.env ready seg cr stk ctx fs arg (by decide) code
  have checked := pairedRead (i := i) b plan hm (kp.root.trans src.selected.root) ready.world
  refine ⟨m,pos,(checked.history.map (Q := Edges w e sig i j a)
    (fun _ _ _ _ _ hit => hit.1)).weaken ?_⟩
  rintro l c ⟨path,_,answer,cc⟩
  have res := answerPost answer
  exact ⟨RunGuardCold.Fresh.readFinish ent.src call pre src hist rd kc kp dk fresh hd mt
    (path.map fun _ _ _ _ _ s => .inr (.inr s.2))
    (path.map fun _ _ _ _ _ s => (segment s.1).control.1)
    (RunGuardCold.mxcsrSpan path fun hit => (segment hit.1).check.1.1.2) res cc,answer,cc⟩

end Kernel.Proofs.Direct.ChildData.Measured
