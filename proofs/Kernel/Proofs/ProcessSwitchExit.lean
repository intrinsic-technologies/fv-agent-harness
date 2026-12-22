import Kernel.Proofs.VisitExitGroupTail
import Kernel.Spec.Guarantees.ProcessView.Calls

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (OrdinaryCall)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.SysTransition.Driver.Framed (Prefix)
open SlotModel.ProcessExit.VisitExitGroup (exitTyped exitReap)
open Assembly.Slice (LaterUser)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i : Fin 16} {k j l n : Nat} {ip : Addr}

theorem beforeUser {P : Check} {R : Resume.Post}
    (plan : Resume.PlanCost e sig P n k x R)
    (kernel : ∀ {t a c o}, P t a c o → c.cpu.CPL = 0)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (priv : x.cpu.CPL = 0) (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t c, k + n ≤ t ∧ t < l ∧ Span e sig P k x t c ∧ traceWith e sig b t = c ∧ R t c := by
  have early {t c} (path : Span e sig P k x t c) (hi : t ≤ l) : t < l := by
    apply Nat.lt_of_le_of_ne hi
    rintro rfl
    have eq := (path.traced actual cov).2.1
    have zero := path.fold (fun _ z => z.cpu.CPL = 0) priv
      fun _ _ _ _ _ _ step => kernel step
    rw [eq,zero] at user
    contradiction
  rcases plan.until le with ⟨t,c,path,lo,hi,out⟩ | ⟨c,path⟩
  · exact ⟨t,c,lo,early path hi,path,(path.traced actual cov).2.1,out⟩
  exact (Nat.lt_irrefl _ (early path (Nat.le_refl _))).elim

variable [Kernel.Proofs.NetworkConfig]

theorem ordinaryEnd (hw : valid w) {o : StepObs} (tick : OrdinaryCall w e sig k x y o) :
    y.cpu.CPL = 0 := by
  rcases tick with pre | ⟨_,leaf,_⟩
  · obtain ⟨_,_,_,_,_,_,endPriv⟩ := Prefix.passive (b := x) hw pre
    exact endPriv
  exact leaf.1.1.kernel.priv.2

theorem exitDead (hb : Booted pin w e b)
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : ProcessView.nr (traceWith e sig b) j = 25)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t, j < t ∧ t < l ∧ ¬ Transport.live ProcessRun.lm (traceWith e sig b t) i := by
  have num : regRax (traceWith e sig b j).cpu = 25 :=
    BitVec.eq_of_toNat_eq (by simpa [ProcessView.nr] using nr)
  obtain ⟨_,_,head⟩ := exitTyped call num
  obtain ⟨k,y,lo,hi,_,_,ex,_⟩ := beforeUser head (fun tick => ordinaryEnd hb.1 tick)
    rfl call.covered call.call.entered.2.2.1 lt user
  obtain ⟨_,reap⟩ := exitReap ex hb src
  obtain ⟨t,c,lo',hi',_,actual,_,_,_,_,_,_,_,_,_,_,orphan,_,_,_,_,_,_,_,mem⟩ :=
    beforeUser reap (fun tick => tick.kernelEnd) ex.state ex.covered
      ex.selected.ready.core.priv (Nat.le_of_lt hi) user
  refine ⟨t,by omega,hi',?_⟩
  rw [actual]
  exact fun live => ((SlotModel.ProcessRun.Orphan.final_live orphan mem i).mp live).1 rfl

theorem exitDifferent (hb : Booted pin w e b)
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : ProcessView.nr (traceWith e sig b) j = 25)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (pid : NetRun.PidRun (traceWith e sig b) l)
    (now : Transport.live ProcessRun.lm (traceWith e sig b l) i) :
    ProcessView.pid (traceWith e sig b) l i ≠ ProcessView.pid (traceWith e sig b) j i := by
  intro same
  obtain ⟨t,lo,hi,dead⟩ := exitDead hb src call nr lt user
  exact dead (pid.history.same j (Nat.le_of_lt lt) call.call.entered.1 i
    (.inl src.user.runnable) now (congrArg UInt32.toNat same)
    t (Nat.le_of_lt lo) (Nat.le_of_lt hi))

end Kernel.Proofs.Direct.ProcessSwitch
