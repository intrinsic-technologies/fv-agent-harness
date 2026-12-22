import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.AssemblyStrongFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k m n : Nat} {a b : PlatformState} {i : Fin 16} {ip r : Addr}

theorem framedAnswerPlan (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e)
    (cert : Driver.Framed.Safe.Proof n (view a) (Answer i (view a) r)) :
    Resume.PlanCost e sig (Driver.Framed.Step w e sig) n k a (Scheduled w e sig b j i ip k a n r) := by
  apply (Driver.Framed.follow (sig := sig) (k := k) he src.selected cert (.refl _)).history.weaken
  rintro l c ⟨path0,len,sel,keep,data,y,q,mt⟩
  have path := Driver.Framed.Step.path path0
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

theorem Prefix.pid {x c : PlatformState} {o : StepObs} (s : Prefix w e sig k x c o) :
    PidStep w e sig k x c o :=
  s.elim (fun g => .inl g.1.1) (fun f => .inr f.1.1.1)

theorem framedPidAnswer (h : IssuedCall w e sig b j i n ip)
    (ans : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      Resume.PlanCost e sig (Driver.Framed.Step w e sig) m k a (Scheduled w e sig b j i ip k a m r)) :
    ∃ cost, (cost = m ∨ cost = m+13) ∧
      Resume.PlanCost e sig (Prefix w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
          j+1+cost ≤ l ∧ ∃ k a, Scheduled w e sig b j i ip k a m r l d) := by
  obtain ⟨c,sz,entry⟩ := h.entryDriverChecked
  refine ⟨c+m,by omega,?_⟩
  apply ((entry.map (Q := Prefix w e sig) fun _ _ _ _ _ s => .inl s).history).bind
  rintro k a ⟨path,lo,ent⟩
  apply ((ans ent).map (Q := Prefix w e sig) fun _ _ _ _ _ s => .inr s).history.weaken
  rintro l d ⟨tail,hi,out⟩
  exact ⟨(path.trans tail).map fun _ _ _ _ _ s => Prefix.pid s,by omega,k,a,out⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
