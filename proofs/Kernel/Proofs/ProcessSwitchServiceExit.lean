import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessSwitchExit

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (OrdinaryCall PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.ProcessExit.VisitExitGroup (exitTyped exitReap)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {o : StepObs}
  {b a c : PlatformState} {i j k n : Nat} {ip x : Addr}

theorem beforeByte {P : Check} {R : Resume.Post}
    (plan : Resume.PlanCost e sig P n k a R)
    (actual : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k) (le : k ≤ j)
    (diff : peek (traceWith e sig b (j+1)).cpu.external x ≠ peek (traceWith e sig b j).cpu.external x)
    (stable : Edge e sig j (traceWith e sig b j) (traceWith e sig b (j+1)) (obsWith e sig b j) →
      P j (traceWith e sig b j) (traceWith e sig b (j+1)) (obsWith e sig b j) →
      peek (traceWith e sig b (j+1)).cpu.external x = peek (traceWith e sig b j).cpu.external x) :
    ∃ t y, k+n ≤ t ∧ t ≤ j ∧ Span e sig P k a t y ∧ traceWith e sig b t = y ∧ R t y := by
  have bound {t y} (path : Span e sig P k a t y) : t ≤ j := by
    apply Nat.le_of_not_lt
    intro later
    have steps := path.map (Q := fun r u v obs => Edge e sig r u v obs ∧ P r u v obs)
      fun _ _ _ _ edge hit => ⟨edge,hit⟩
    obtain ⟨edge,hit⟩ := (steps.traced actual cov).2.2 j le later
    exact diff (stable edge hit)
  rcases plan.until (Nat.le_succ_of_le le) with ⟨t,y,path,lo,_,out⟩ | ⟨_,path⟩
  · exact ⟨t,y,lo,bound path,path,(path.traced actual cov).2.1,out⟩
  exact (Nat.not_succ_le_self j (bound path)).elim

theorem guardedSlot (edge : Edge e sig k a c o)
    (guarded : Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a)) :
    Frame (c6iMetalLayout.slotRange 0).contains a.cpu.external c.cpu.external := by
  intro p hp
  have kept := guarded.2.1 c o edge p hp
  rw [(raised_fields (sig k) a).2.2.2.2.1] at kept
  exact kept

variable [Kernel.Proofs.NetworkConfig]

theorem ordinarySlot (hw : valid w) (hit : OrdinaryCall w e sig k a c o) :
    Frame (c6iMetalLayout.slotRange 0).contains a.cpu.external c.cpu.external := by
  rcases hit with pre | ⟨_,leaf,_⟩
  · rcases pre with first | code
    · exact SlotModel.ProcessRun.debug_slots first.1.1.1.1.1 0
    exact SlotModel.ExitStep.slot (i := 0) (f := 0) (.inl code.1.1.1.request.kernel) hw 0
  exact SlotModel.ExitStep.slot (i := 0) (f := 0) (.inl leaf.1.1.kernel) hw 0

theorem exitServiceByte (entry : PhysicalEntry LiveQueueVisits w e sig b i 0)
    (call : IssuedCall w e sig b i 0 n ip)
    (nr : ProcessView.nr (traceWith e sig b) i = 25)
    (ij : i < j) (region : (c6iMetalLayout.slotRange 0).contains x)
    (live : ∀ t, i < t → t ≤ j → Transport.live ProcessRun.lm (traceWith e sig b t) 0) :
    peek (traceWith e sig b (j+1)).cpu.external x = peek (traceWith e sig b j).cpu.external x := by
  apply Classical.byContradiction
  intro diff
  have hb := entry.here.boot
  have num : regRax (traceWith e sig b i).cpu = 25 :=
    BitVec.eq_of_toNat_eq (by simpa [ProcessView.nr] using nr)
  obtain ⟨_,_,head⟩ := exitTyped call num
  obtain ⟨k,y,lo,hi,_,_,ex,_⟩ :=
    beforeByte head rfl call.covered ij diff fun _ hit => ordinarySlot hb.1 hit x region
  obtain ⟨_,reap⟩ := exitReap ex hb entry.src
  obtain ⟨t,c,lo',hi',_,actual,_,_,_,_,_,_,_,_,_,_,orphan,_,_,_,_,_,_,_,mem⟩ :=
    beforeByte reap ex.state ex.covered hi diff fun edge hit =>
      guardedSlot edge (hit.guard hb rfl edge).2.1 x region
  have alive := live t (by omega) hi'
  rw [actual] at alive
  exact ((SlotModel.ProcessRun.Orphan.final_live orphan mem 0).mp alive).1 rfl

end Kernel.Proofs.Direct.ProcessSwitch
