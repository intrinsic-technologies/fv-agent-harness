import Kernel.Proofs.ChildCreatePeerIO
import Kernel.Proofs.ChildDataReadReturn
import Kernel.Proofs.ChildDataReturn
import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessSwitch (Approach byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n l : Nat} {i q : Fin 16} {ip : Addr}

theorem Exclusive.scalarIO (old : Exclusive (traceWith e sig b j) q)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (small : (regRax (traceWith e sig b j).cpu).toNat < 2) (other : i ≠ 1)
    (lt : j < l) (cov : CoveredPrefix e sig b l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
  obtain ⟨k,a,front,le,arr⟩ := KeyHandoff.before_user
    (ProcessFiles.arrival ent call rfl (Nat.lt_trans small (by decide)))
    rfl call.covered (fun tick => tick.2.1) lt user
  obtain ⟨cover,actual,_⟩ := front.traced rfl call.covered
  have start := front.fold (fun t _ => j+1 ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  have opened := old.ioStart arr
  have hw := ent.here.boot.1
  have limit : (regRax (traceWith e sig b j).cpu).toNat < 4 := Nat.lt_trans small (by decide)
  rcases show (regRax (traceWith e sig b j).cpu).toNat = 0 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 1 from by omega with read | write
  · rw [read] at arr
    obtain ⟨cost,pos,plan⟩ := ChildData.Measured.wideFresh ent call arr
    obtain ⟨t,c,lo,hi,_,atT,rp,answer,_⟩ := byUser plan
      (fun step => step.1.1.1.1.control.1.priv.1) actual cover le user
    obtain ⟨_,_,_,_,_,_,z,result,_,stable⟩ := ChildData.Measured.answerPost answer
    have body := readBody (a := a) SlotModel.SysRead.fresh_stack opened.count result
    exact old.ioReply ent call limit other rp atT (by omega) hi cov user run
      (opened.ioBody (y := c) (body.trans (stable.mono fun _ hp => bodyStable hw hp)))
  rw [write] at arr
  obtain ⟨cost,pos,plan⟩ := ChildData.Wide.wideFresh ent call arr
  obtain ⟨t,c,lo,hi,_,atT,rp,res,_⟩ := byUser plan
    (fun step => step.1.1.1.control.1.priv.1) actual cover le user
  obtain ⟨_,_,_,_,_,_,z,result,_,stable⟩ := res
  obtain ⟨_,_,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,mt⟩ := arr
  obtain ⟨_,_,writer,_⟩ := RunGuardCold.Fresh.writeEntry call ent.src pre src hist rd kc fresh hd mt
  have body := writeBody writer writer.tables.balanced opened other result
  exact old.ioReply ent call limit other rp atT (by omega) hi cov user run
    (opened.ioBody (y := c) (body.trans (stable.mono fun _ hp => bodyStable hw hp)))

end Kernel.Proofs.Direct.ChildCreate
