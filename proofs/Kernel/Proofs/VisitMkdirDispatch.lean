import Kernel.Proofs.VisitMkdirFramed
import Kernel.Proofs.FamilyFilesLeaf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History.VisitMkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n : Nat} {a b c : PlatformState} {i : Fin 16} {ip r : Addr} {y : View}

theorem scheduledOf (src : AtDispatchEntry w e sig b j i ip k a)
    (path : Span e sig (Step w e sig) k a l c) (len : k + n ≤ l)
    (sel : Kernel.Proofs.Direct.SlotModel.Selected w e i c) (keep : Kernel.Proofs.Direct.SlotModel.Kept a c)
    (data : Kernel.Proofs.Direct.SlotModel.DataKept a c)
    (q : Answer i (view a) r y) (mt : Matches y (view c)) :
    Scheduled w e sig b j i ip k a n r l c := by
  have atSched := q.atSchedule src.origin mt
  have ans : ScheduledAnswer w e (traceWith e sig b) j i r c := by
    refine ⟨sel,data.ordinary src.data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro index hi
    have word := atSched.words index hi
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
    exact word
  have fr : CallFrame i a.cpu.external c.cpu.external :=
    fun p hp => (mt.mem p hp.2).trans (q.frame p hp.1)
  have dispatch := src.prefixOf (Step.path path)
  have queued : Queued w e (traceWith e sig b) j i r c :=
    ⟨ans,fun p hp => fr.fromInputs src.frame p ⟨hp.2,hp.1⟩,
      (ans.state i).trans src.origin.runnable,dispatch.current⟩
  exact ⟨src,path,len,queued,dispatch,Step.conditions path src.conditions sel.ready sel.kernel,
    keep,data,fr⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History.VisitMkdir

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry fileLeaf leafHistory)
open RunGuardCold.Fresh (HistKept EndAt Replied FreshKeep finishAt)
open NetRun.DenialVisit (Leaf Widen OrdinaryCall DebugProtection PhysicalRow PhysicalEntry
  PhysicalTick PassiveEffects VisitInvariant passivePlan prefixVisitEffects transferHeld)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

def VisitTick (B : Check) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t x y o => OrdinaryCall w e sig t x y o ∨ B t x y o

def Final (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (i : Fin 16) : Resume.Post := fun l d =>
  AnswerStop w e sig b j i l d ∧ d.cpu.CPL = 0 ∧
    Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n m : Nat} {i : Fin 16} {ip : Addr} {B : Check} {V : Resume.Post}

theorem deniedPlan {r : Addr} {cost : Nat} (call : IssuedCall w e sig b j i n ip)
    (deny : ∀ {x : View}, SlotModel.SysTransition.Origin (traceWith e sig b) j i ip x →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof cost x (SlotModel.SysTransition.Answer i x r)) :
    ∃ c, cost ≤ c ∧ Resume.PlanCost e sig (VisitTick B w e sig) c (j+1) (traceWith e sig b (j+1))
      (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
        j+1+c ≤ l ∧ ∃ k a, SlotModel.SysTransition.History.Scheduled w e sig b j i ip k a
          cost r l d) := by
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  refine ⟨c0+cost,by omega,?_⟩
  refine (first.history.map (Q := VisitTick B w e sig)
    fun _ _ _ _ _ hit => .inl (.inl (.inl hit))).bind ?_
  rintro k a ⟨pre0,lo0,ent⟩
  apply ((SlotModel.SysTransition.Driver.Framed.follow (k := k) (sig := sig) call.env ent.selected
    (deny ent.origin) (.refl _)).history.map (Q := VisitTick B w e sig)
    fun _ _ _ _ _ s => .inl (.inl (.inr s))).weaken
  rintro l c ⟨path,len,sel,keep,data,y,q,mt⟩
  have hpath := SlotModel.SysTransition.Driver.Framed.Step.path path
  have sched := SlotModel.SysTransition.History.VisitMkdir.scheduledOf ent hpath len sel keep data q mt
  have pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a :=
    pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  exact ⟨pre.trans (hpath.map fun _ _ _ _ _ s => Or.inr s),by omega,k,a,sched⟩

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
