import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.ProcessRunKillFramed
import Kernel.Proofs.ProcessRunKillScanStrong
import Kernel.Proofs.ProcessRunKillFamily

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep ScheduledAnswer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr}

theorem killTyped (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 26)
    (ok : (∃ v cost, Rejected (traceWith e sig b) j v cost) ∨ ScanCall (traceWith e sig b) j i) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (OrdinaryCall w e sig) cost (j+1)
      (traceWith e sig b (j+1)) (fun l d => ∃ r, KillVisit w e sig b j n i ip r l d) := by
  have he := call.env
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  have hcost : ∃ cost, 224 ≤ cost ∧ ∀ {k a},
      SysTransition.AtDispatchEntry w e sig b j i ip k a →
      SysTransition.Driver.Framed.Safe.Proof cost (view a)
        (fun z => ∃ r, KillAnswer i (view a) r z) := by
    rcases ok with ⟨v,cost,rej⟩ | sc
    · exact ⟨cost,rej.bound,fun ent =>
        (Framed.kill_answer ent.origin nr rej).weaken fun z hz => ⟨v,hz⟩⟩
    · exact ⟨scanTotal (traceWith e sig b) j i,by have := scanTotal_bound (s := traceWith e sig b) (j := j) (i := i); omega,
        fun ent => (Framed.kill_answer_scan ent.origin nr sc).weaken fun z ⟨r,ans,_⟩ => ⟨r,ans⟩⟩
  obtain ⟨cost,low,cert⟩ := hcost
  refine ⟨c0 + cost,by omega,?_⟩
  refine (first.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inl (Or.inl hit)).bind ?_
  rintro k a ⟨pre0,lo0,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  apply ((SysTransition.Driver.Framed.follow (k := k) (sig := sig) he ent.selected (cert ent)
    (.refl _)).history.map (Q := OrdinaryCall w e sig) fun _ _ _ _ _ t => .inl (.inr t)).weaken
  rintro l d ⟨hist,hi,sel,_,data,v,⟨r,out⟩,mt⟩
  have path := SysTransition.Driver.Framed.Step.path hist
  have atSched := out.serviced ent.origin mt
  have answer : ScheduledAnswer w e (traceWith e sig b) j i r d := by
    refine ⟨sel,data.ordinary ent.data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro t ht
    have word := atSched.words t ht
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  obtain ⟨cov,eq,_⟩ := path.traced ent.state ent.covered
  refine ⟨r,⟨call,nr,by omega,cov,eq,?_,answer,SysTransition.History.Step.conditions path
    ent.conditions sel.ready sel.kernel,?_,?_⟩⟩
  · exact pre.trans (path.map fun _ _ _ _ _ hit => .inr hit)
  · intro p hp
    exact (mt.mem p hp.2).trans ((out.frame p hp.1).trans (ent.frame p hp.2))
  · exact SlotModel.ProcessRun.dispatch_reads he sel.ready.world
      (pre0.map fun _ _ _ _ _ hit => hit.1.1.1.1.1) path

end Kernel.Proofs.Direct.SlotModel.ProcessKill
