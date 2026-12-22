import Harness.Proofs.ProcessDisclosureReadVisits
import Harness.Proofs.ProcessCut
import Kernel.Proofs.BlockFrameRetry
import Kernel.Proofs.AssemblyPipeEffects
import Kernel.Proofs.ChildRowSingleCut
import Kernel.Proofs.ChildRowWorkerSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Checked.Execution (traceWith)
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {row : Row} {u l : Nat} {sp ret : Addr} {a : PlatformState}

theorem ReadReady.paired (h : ReadReady r row u sp ret)
    (handler : ChildRow.WorkerPlan)
    (boot : Booted pin r.world r.env r.initial) (cov : r.Covered l)
    (lt : u < l) (user : (r.state l).cpu.CPL = 3)
    (start : traceWith r.env r.signals r.initial u = a)
    (mem : restricted r.world a.cpu.external) :
    ∃ v, v < l ∧ ReadRun r row u v sp ret ∧ SingleRead r row u v ∧
      WorkerBody r u v sp ret a := by
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have actual (t : Nat) (le : t ≤ l) :
      r.state t = traceWith r.env r.signals r.initial t := sim.state (cov.mono le)
  have here := actual u (Nat.le_of_lt lt)
  have eq := here.trans start
  rw [← eq] at mem ⊢
  rw [actual l (Nat.le_refl _)] at user
  obtain ⟨o,used,kind,obj⟩ := h.selected
  obtain ⟨_,pos,plan⟩ := handler (u := u) (sig := r.signals) (p := row)
    boot.2.1 h.ready h.segments h.caller h.stack h.ctx h.arg h.different h.code used kind obj
  have pair := SlotModel.SysTransition.PipeEffects.pairedRows
    (J := SlotModel.UserCopy.Bulk.slotStores true 1) r.initial plan (fun hit => hit.2)
    mem boot.1 SlotModel.SysTransition.slotStores_dma (SlotModel.SysTransition.slotStores_nic boot.1)
  have covered := sim.covered.mp (cov.mono (Nat.le_of_lt lt))
  obtain ⟨v,c,lower,hi,path,seen,⟨track,_,result,code⟩,_⟩ := ProcessSwitch.beforeUser pair
    (fun step => (SlotModel.SysTransition.CodeCheck.control step.1.2).1.priv.2)
    here.symm covered h.ready.core.priv (Nat.le_of_lt lt) user
  have finish := (actual v (Nat.le_of_lt hi)).trans seen
  rw [← finish] at path track result code
  have steps := (track.traced here.symm covered).2.2
  refine ⟨v,hi,⟨by omega,?_,result,code⟩,
    ChildRow.singleOfSteps (s := r.state) (u := u) (v := v) ?_ row,?_⟩
  · intro t lo top
    rw [actual (t+1) (by omega)]
    exact (SlotModel.SysTransition.CodeCheck.control (steps t lo top).2).1.priv.2
  · intro t lo top
    rw [actual t (by omega),actual (t+1) (by omega)]
    exact ⟨_,(steps t lo top).1⟩
  refine ⟨path.map (fun _ _ _ _ _ hit => hit.2),
    track.map (fun _ _ _ _ _ hit => (SlotModel.SysTransition.CodeCheck.control hit.2).1),
    RunGuardCold.mxcsrSpan track (fun hit => (SlotModel.SysTransition.CodeCheck.check hit.2).1.2),?_⟩
  obtain ⟨rd,seg,kp,dk,caches,back,y,⟨post,_⟩,same,stable⟩ := result
  exact ⟨rd,seg,kp,dk,caches,back,y,post,same,stable⟩

theorem readVisitsAtCuts (handler : ChildRow.WorkerPlan) (retain : BlockFrame.AtRetry)
    (returns : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b) :
    AtCuts ReadVisits := by
  intro r ed pinned t cov
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  refine readVisitsOfSchedules ?_ ?_ (returns boot) (ProcessCut.covered cov)
  · intro p t l sp ret a h
    exact h.paired handler
  intro owner ret idle first idx flag d x t a j h jd pending
  exact retain h jd pending

end Harness.Proofs.ProcessDisclosure.Capture
