import Kernel.Proofs.SysTransitionAssembly
import Kernel.Proofs.SysTransitionMasked
import Kernel.Proofs.UserRunFirst
import Kernel.Proofs.SysTransitionPidContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (lm field fieldAddr)
open Kernel.Proofs.Direct.SlotModel.Schedule (owner current modeAddr mode_nat mode_inside Parked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n : Nat} {b c d : PlatformState} {i : Fin 16} {ip entry sp : Addr}

theorem PidVisit.conditions (p : PidVisit w e sig b j n i ip l d) :
    UserRun.Conditions w sig l d := by
  obtain ⟨_,_,_,out⟩ := p.route
  exact out.conditions

theorem PidVisit.index (p : PidVisit w e sig b j n i ip l d) :
    j+203 ≤ l ∧ CoveredPrefix e sig b l ∧ traceWith e sig b l = d := by
  obtain ⟨t,_,path,out⟩ := p.route
  have start : j+1 ≤ t := path.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le.step prev)
  have := out.length
  exact ⟨by omega,out.dispatch.covered,out.dispatch.state⟩

theorem PidVisit.parked (p : PidVisit w e sig b j n i ip l d)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k c j (traceWith e sig b j))
    (src : UserRun.AtUser w sig k i c) (mode : memLoad c.cpu.external (modeAddr i) 32 = 0) :
    Parked i (field (traceWith e sig b j) i lm.procPidOff).toBitVec
      (pidValue (traceWith e sig b j) i) d.cpu.external := by
  have fr := (UserRun.UserEdge.protect path src).2.1
  apply Parked.of_answer p.issued.start.origin p.queued.answer
  refine (p.queued.mode i).trans ((fr.load (n := 32) ?_).trans mode)
  refine ⟨(mode_inside i).1,(mode_inside i).2.1,?_⟩
  intro a lo hi
  left
  change 0x200000 ≤ a.toNat ∧ a.toNat < 0x1200000
  rw [mode_nat] at lo hi
  omega

theorem IssuedCall.checkedAt (h : IssuedCall w e sig b j i n ip)
    (le : k ≤ j) (atK : traceWith e sig b k = c)
    (history : Span e sig (UserRun.UserEdge w e sig b i) k c (j+1) (traceWith e sig b (j+1))) :
    UserRun.Checked w e sig b j (traceWith e sig b j) i := by
  have edge := (history.traced atK (h.covered.mono (Nat.le_succ_of_le le))).2.2
    j le (Nat.lt_succ_self _)
  exact (edge.user h.call.entered.1).1

theorem IssuedCall.firstPick (h : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31)
    (src : UserRun.AtUser w sig k 0 c)
    (first : Registry.FirstState (traceWith e sig b) k)
    (atK : traceWith e sig b k = c)
    (path : Span e sig (UserRun.UserEdge w e sig b 0) k c j (traceWith e sig b j))
    (owned : owner c.cpu.external = 0) (ctx : RoleLoader.Context c.cpu.external 1 entry sp) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (Assembly.Tick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (fun l d => PidVisit w e sig b j n 0 ip l d ∧
          current d.cpu.external = 0 ∧ owner d.cpu.external = 0 ∧
          memLoad d.cpu.external (fieldAddr 1 688) 32 = 1 ∧
          RoleLoader.Context d.cpu.external 1 entry sp ∧
          memLoad d.cpu.external (Direct.Schedule.procTF 0 + 112) 64 = 1) := by
  obtain ⟨pid,run⟩ := UserRun.UserEdge.firstTasks path src first atK
  have fp := UserRun.UserEdge.fpuOwner path src
  have saved := UserRun.UserEdge.savedContext path src ctx
  obtain ⟨cost,size,plan⟩ := h.getpidTicks nr
  refine ⟨cost,size,plan.weaken ?_⟩
  intro l d visit
  have q := visit.queued
  obtain ⟨_,next,result⟩ := q.firstTasks pid run
  exact ⟨visit,q.currentWord,q.owner.trans (fp.trans owned),next,
    q.context (by decide : (1 : Fin 16) ≠ 0) saved,result⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
