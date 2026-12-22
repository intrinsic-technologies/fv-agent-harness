import Kernel.Proofs.ProcessSwitchImageNet
import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.ProcessPipeFreshQuiet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.ImageNet
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.Schedule (HeldBytes)
open Assembly.Slice (AnswerStop)
open ProcessPipeCall (FreshQuiet)
open PipeRetry (Bound OtherCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i v : Fin 16} {j k l d n : Nat} {P : Check} {R : Resume.Post}

structure Tick (i : Fin 16) (_k : Nat) (a c : PlatformState) (_o : StepObs) : Prop where
  priv : a.cpu.CPL = 0
  files : Frame Registry.fileBytes a.cpu.external c.cpu.external
  tables : UserRun.TableFrame a c
  slot : ∀ v, v ≠ i → Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external

def Finish (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) : Resume.Post := fun l c =>
  AnswerStop w e sig b j i l c ∧
  (∀ v, v ≠ i → Frame (HeldBytes v) (traceWith e sig b j).cpu.external c.cpu.external) ∧
  ∀ v, Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external c.cpu.external

def Cut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (d : Nat) : Prop :=
  ∃ l c, j < l ∧ l ≤ d ∧ AnswerStop w e sig b j i l c ∧
    (∀ v, v ≠ i → Frame (IssueBytes v) (traceWith e sig b j).cpu.external c.cpu.external ∧
      Frame (UserState.Reads v) (traceWith e sig b j).cpu.external c.cpu.external) ∧
    FreshQuiet (Execution.traceWith e sig b) (j+1) l ∧
    ∀ v, Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external c.cpu.external

theorem Cut.image (out : Cut w e sig b j i d) (ne : v ≠ i) :
    ImageCut w e sig b v j d := by
  obtain ⟨_,_,lo,hi,⟨_,ready⟩,peer,_,fx⟩ := out
  exact ImageCut.ofAnswer lo hi ready (peer v ne).1 (peer v ne).2 ne (fx v)

theorem Cut.other (out : Cut w e sig b j i d) : OtherCut w e sig b i j d := by
  obtain ⟨l,c,lo,hi,⟨_,ready⟩,peer,quiet,_⟩ := out
  refine ⟨l,c,lo,hi,approachAnswer ready,?_,fun _ lt before _ _ _ _ _ =>
    quiet.noCommit lt before⟩
  intro v blocked
  have ne : v ≠ i := by
    rintro rfl
    exact absurd (ready.runnable.symm.trans blocked.1) (by decide)
  exact ⟨ne,peer v ne⟩

theorem quietSpan (boot : Booted pin w e b) (actual : traceWith e sig b k = a)
    (cov : CoveredPrefix e sig b k) (path : Span e sig (Tick i) k a l c) :
    FreshQuiet (Execution.traceWith e sig b) k l := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  exact FreshQuiet.span sim (sim.covered.mpr (path.traced actual cov).1)
    ((sim.state (sim.covered.mpr cov)).trans actual) path fun h => h.files

theorem byBound (boot : Booted pin w e b) (actual : traceWith e sig b k = a)
    (cov : CoveredPrefix e sig b k) (le : k ≤ d) (bound : Bound e sig b d)
    (plan : Resume.PlanCost e sig (Tick i) n k a R) :
    ∃ l c, k+n ≤ l ∧ l ≤ d ∧ Span e sig (Tick i) k a l c ∧ traceWith e sig b l = c ∧ R l c := by
  have early {l c} (path : Span e sig (Tick i) k a l c) : l ≤ d := by
    apply Nat.le_of_not_lt
    intro lt
    cases bound with
    | user _ user =>
      have priv := ((path.traced actual cov).2.2 d le lt).priv
      exact absurd (priv.symm.trans user) (by decide)
    | change _ _ commit _ =>
      exact (quietSpan boot actual cov path).noCommit le lt commit
  rcases plan.until (Nat.le_succ_of_le le) with ⟨l,c,path,lo,_,out⟩ | ⟨c,path⟩
  · exact ⟨l,c,lo,early path,path,(path.traced actual cov).2.1,out⟩
  exact (Nat.not_succ_le_self _ (early path)).elim

theorem finishCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (lo : j < l) (hi : l ≤ d)
    (path : Span e sig (Tick i) (j+1) (traceWith e sig b (j+1)) l c)
    (out : Finish w e sig b j i l c) : Cut w e sig b j i d := by
  refine ⟨l,c,lo,hi,out.1,?_,quietSpan entry.here.boot rfl entry.here.covered path,out.2.2⟩
  intro v ne
  have held := out.2.1 v ne
  have first := entry.log.peerReads ne
  refine ⟨held.mono (fun _ hp => hp.held),?_⟩
  rintro p (slot | page | desc)
  · exact path.fold (fun _ z => peek z.cpu.external p = peek (traceWith e sig b j).cpu.external p)
      (first p (.inl slot)) fun _ _ _ _ prev _ hit => (hit.slot v ne p slot).trans prev
  · exact held p (.inl page.1)
  exact path.fold (fun _ z => peek z.cpu.external p = peek (traceWith e sig b j).cpu.external p)
    (first p (.inr (.inr desc))) fun _ _ _ _ prev _ hit => (hit.tables.fields p desc).trans prev

theorem ofPlan (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (lt : j < d) (bound : Bound e sig b d)
    (plan : Resume.PlanCost e sig P n (j+1) (traceWith e sig b (j+1)) R)
    (step : ∀ {k a c o}, Edge e sig k a c o → P k a c o → Tick i k a c o)
    (stop : ∀ {l c}, R l c → Finish w e sig b j i l c) : Cut w e sig b j i d := by
  obtain ⟨_,_,lo,hi,path,_,out⟩ := byBound entry.here.boot rfl entry.here.covered lt bound
    (plan.map (Q := Tick i) fun _ _ _ _ edge hit => step edge hit)
  exact finishCut entry (by omega) hi path (stop out)

end Kernel.Proofs.Direct.ProcessSwitch.ImageNet
