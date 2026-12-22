import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessSetupExitClock
import Kernel.Proofs.ProcessSetupExitRandom

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits PhysicalPlan VisitInvariant)
open SlotModel.SysTransition (IssuedCall)
open ProcessSwitch (Approach approachAnswer byUser handlerEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 720000
set_option pp.structureInstances false

private theorem copyReply {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 32 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 33)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t d, j < t ∧ t ≤ l ∧ Approach w e sig b t d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  have ent := handlerEntry entry
  have plan : PhysicalPlan VisitInvariant w e sig b (ProcessSetup.Exit.Nonblocking w e sig b j i ip)
      (j+1) (traceWith e sig b (j+1)) := by
    rcases nr with clock | random
    · have num : regRax (traceWith e sig b j).cpu = 32 := BitVec.eq_of_toNat_eq clock
      obtain ⟨cost,pos,path⟩ := SlotModel.ClockRow.clockTables ent call num
      exact ⟨cost,pos,SlotModel.ClockRow.liftCall ent call num path⟩
    have num : regRax (traceWith e sig b j).cpu = 33 := BitVec.eq_of_toNat_eq random
    obtain ⟨cost,pos,path⟩ := SlotModel.RandomRow.randomTables ent call num
    exact ⟨cost,pos,SlotModel.RandomRow.liftCall ent call num path⟩
  obtain ⟨_,pos,phys⟩ := plan
  obtain ⟨m,c,long,ml,span,actual,rp,value,tables⟩ :=
    byUser phys (fun step => step.priv) rfl entry.here.covered lt user
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have reply := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp long value
  obtain ⟨t,d,mt,tl,hist,_,pick,res,_⟩ :=
    byUser reply (fun s => s.1.1.1.request.kernel.priv.1) actual
      (span.traced rfl entry.here.covered).1 ml user
  have files := (SlotModel.SysTransition.Driver.Framed.Step.path hist).fold
    (fun _ y => Frame Registry.fileBytes c.cpu.external y.cpu.external) (.refl _)
    fun _ _ _ _ before _ tick => before.trans tick.files
  refine ⟨t,d,by omega,tl,approachAnswer (pick.ready pos res),pick.post.answer.roles,?_⟩
  exact fun q old => (PreservedTables.files (x := c) (y := d) files).2 q (old.tables tables)

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.clockRandomVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 32 ∨
      (traceWith e sig b d).cpu.GPR[0].toNat = 33)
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
  obtain ⟨_,x,lo,hi,step,roles,kept⟩ := copyReply ent issued nr lt stop
  have state : stateWord x.cpu.external 1 = 1 :=
    (roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (kept q old)

end Kernel.Proofs.Direct.ChildCreate
