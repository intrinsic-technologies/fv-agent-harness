import Kernel.Proofs.ChildCreatePeerAlias
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.VisitFcntlKeep

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun.Fcntl.Quiet.VisitBody (SlotUpdate bodyPlanSlots)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits OrdinaryCall ordinaryCallPlan debugProtection)
open NetRun.DenialVisit.FcntlRow (Answered)
open ProcessSwitch (Approach handlerEntry approachAnswer byUser)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j l n : Nat} {i : Fin 16} {ip : Addr}

private theorem fcntlReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 29)
    (other : i ≠ 1)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  have visit := handlerEntry entry
  obtain ⟨_,_,first⟩ := SlotModel.VisitDescriptor.descPrefix call (.inr (.inr nr))
  obtain ⟨_,path⟩ := RunGuardCold.Cost.bindVariable
    (first.map (Q := OrdinaryCall w e sig) fun _ _ _ _ _ hit => .inl hit)
    (S := fun t d => Answered w e sig b j i ip t d ∧
      Frame (SlotModel.FsRun.Fcntl.Quiet.Outside i) (traceWith e sig b j).cpu.external d.cpu.external ∧
      SlotUpdate i (traceWith e sig b j).cpu.external d.cpu.external) (by
      rintro t c ⟨k,a,pre,_,ent,hist,_,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
      have hd29 : SlotModel.SysTransition.Handler y 29 0x200cae x := by
        rw [nr] at hd
        exact hd
      exact bodyPlanSlots call visit.src pre ent hist sel kp dk fresh hd29 mt nr)
  have phys := ordinaryCallPlan visit (debugProtection entry.here.boot) path fun s => s
  obtain ⟨t,d,jt,tl,_,_,⟨r,post,res,roles,_⟩,_,slots⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  have chk := (visit.log.user visit.src.user.cpu.ready.slot.user.cpl).1
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
    ⟨visit.here,visit.src,chk,call,post⟩
  obtain ⟨a,z,pre,sched,last⟩ := slots
  exact ⟨t,d,by omega,tl,approachAnswer (pk.ready (by decide) res),roles,fun _ old =>
    old.fcntlApplied other entry.src.resources.tables.balanced res.tables.balanced pre sched last⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.fcntlVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 29) (other : p ≠ 1)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  rw [pre] at run old nr
  obtain ⟨_,x,lo,hi,step,roles,kept⟩ :=
    fcntlReply ent issued (BitVec.eq_of_toNat_eq nr) other lt stop
  have state : stateWord x.cpu.external 1 = 1 :=
    (roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (kept q old)

end Kernel.Proofs.Direct.ChildCreate
