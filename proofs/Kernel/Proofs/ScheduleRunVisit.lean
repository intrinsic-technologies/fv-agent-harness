import Kernel.Proofs.ScheduleRunTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j l : Nat}
  {model b c : PlatformState} {o : StepObs} {i : Fin 16} {ip sp : Addr}

def VisitStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) : Check :=
  fun k b c o => ChangeDetail w e sig i k b c o ∨ FreshStep w e sig k b c o

theorem VisitStep.tick (s : VisitStep w e sig i k b c o) (model : PlatformState)
    (site : Resume.Pending (raiseSignal (sig k) b) → Resume.Delivered b c → inText b.cpu.RIP) :
    Assembly.Tick w e sig model k b c o :=
  s.elim (fun h => h.tick model site) fun h => h.tick model site

def Visit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (ip sp : Addr) (k : Nat) (b : PlatformState) (l : Nat) (c : PlatformState) : Prop :=
  ∃ j a, k + 83 ≤ j ∧ j + 157 ≤ l ∧
    Span e sig (ChangeDetail w e sig i) k b j a ∧ Changed w e i 0 b a ∧
    Span e sig (FreshStep w e sig) j a l c ∧ FreshVisit w e sig (successor i) ip sp j a l c

theorem Visit.control (h : Visit w e sig i ip sp k b l c) : RunControl c := by
  obtain ⟨_,_,_,_,_,_,_,fresh⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,out,_⟩ := fresh
  exact out.entered.control

theorem Visit.traced (h : Visit w e sig i ip sp k b l c)
    (atK : traceWith e sig model k = b) (cov : CoveredPrefix e sig model k) :
    ∃ j, k + 83 ≤ j ∧ j + 157 ≤ l ∧ CoveredPrefix e sig model l ∧ traceWith e sig model l = c ∧
      Changed w e i 0 b (traceWith e sig model j) ∧
      FreshVisit w e sig (successor i) ip sp j (traceWith e sig model j) l c := by
  obtain ⟨j,a,lo,hi,path,changed,last,fresh⟩ := h
  obtain ⟨cv,atJ,_⟩ := path.traced atK cov
  obtain ⟨done,atL,_⟩ := last.traced atJ cv
  refine ⟨j,lo,hi,done,atL,?_⟩
  rw [atJ]
  exact ⟨changed,fresh⟩

theorem change_to_user (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (ctx : RoleLoader.Context b.cpu.external (successor i) ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Resume.PlanCost e sig (VisitStep w e sig i) 240 k b (Visit w e sig i ip sp k b) := by
  have first := change_plan (sig := sig) (k := k) (v := 0) env sel atSched cur owned run
    (FxState.valid_loaded (i := successor i) ctx.fx) ctx.root ctx.fs (by decide)
  refine (first.history.map (Q := VisitStep w e sig i) (fun _ _ _ _ _ s => .inl s)).bind
    (m := 157) ?_
  rintro j a ⟨path,lo,changed⟩
  have last := changed.fresh (k := j) (sig := sig) env ctx ipLow spLow
  apply (last.history.map (Q := VisitStep w e sig i) (fun _ _ _ _ _ s => .inr s)).weaken
  rintro l c ⟨tail,hi,out⟩
  exact ⟨j,a,lo,hi,path,changed,tail,out⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
