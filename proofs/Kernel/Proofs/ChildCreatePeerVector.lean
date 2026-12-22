import Kernel.Proofs.ChildCreatePeerScalar
import Kernel.Proofs.ChildCreateVector
import Kernel.Proofs.ChildDataVectorReply
import Kernel.Proofs.ChildRowWide
import Kernel.Proofs.ProcessPipeVectorRowsHeaderPrefix

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessSwitch (Approach byUser)

theorem Exclusive.allIO {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n l : Nat} {i q : Fin 16} {ip : Addr}
    (old : Exclusive (traceWith e sig b j) q)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (small : (regRax (traceWith e sig b j).cpu).toNat < 4) (other : i ≠ 1)
    (lt : j < l) (cov : CoveredPrefix e sig b l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
  by_cases single : (regRax (traceWith e sig b j).cpu).toNat < 2
  · exact old.scalarIO ent call single other lt cov user run
  obtain ⟨k,a,front,le,arr⟩ := KeyHandoff.before_user
    (ProcessFiles.arrival ent call rfl (Nat.lt_trans small (by decide)))
    rfl call.covered (fun tick => tick.2.1) lt user
  obtain ⟨cover,actual,_⟩ := front.traced rfl call.covered
  have start := front.fold (fun t _ => j+1 ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  have opened := old.ioStart arr
  rcases show (regRax (traceWith e sig b j).cpu).toNat = 2 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 3 from by omega with read | write
  · rw [read] at arr
    have scalar : ProcessPipeVector.Rows.Wide.Scalar true :=
      ChildRow.wideScalar ChildRow.readCommit ProcessPipeVector.Rows.Wide.lookup
    obtain ⟨cost,pos,plan⟩ := ChildData.Vector.freshReadv scalar ent call arr
    obtain ⟨t,c,lo,hi,span,atT,rp,_⟩ := byUser plan
      (fun step => step.1.1.1.control.1.priv.1) actual cover le user
    refine old.ioReply ent call small other rp atT (by omega) hi cov user run
      (opened.ioRows (t := t) (y := c) actual cover (by omega)
        (span.map fun _ _ _ _ _ step => step.1.1.2) ?_)
    intro r low high rise
    have step := (span.traced actual cover).2.2 r low high
    have drop := (step.2 (traceWith e sig b) rfl rfl q (Nat.ne_of_gt rise)).1
    exact Nat.lt_asymm rise drop
  rw [write] at arr
  obtain ⟨cost,pos,plan⟩ := ChildData.Vector.freshWritev ent call arr
  obtain ⟨t,c,lo,hi,span,atT,rp,_⟩ := byUser plan
    (fun step => step.1.1.1.control.1.priv.1) actual cover le user
  obtain ⟨_,_,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,mt⟩ := arr
  obtain ⟨_,_,_,env,fs,_⟩ :=
    RunGuardCold.Fresh.writevFreshEntry call ent.src pre src hist rd kc fresh hd mt
  refine old.ioReply ent call small other rp atT (by omega) hi cov user run
    (opened.ioRows (t := t) (y := c) actual cover (by omega)
      (span.map fun _ _ _ _ _ step => step.1.1.2) ?_)
  intro r low high rise
  have step := (span.traced actual cover).2.2 r low high
  exact noRaise opened fs.balanced other (fd := (view a).regs[6])
    (vectorSelected env.ctx.tree actual low step.2 rise)

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)

theorem Exclusive.ioVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat < 4) (other : p ≠ 1)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have num : (regRax (Checked.Execution.traceWith e sig b d).cpu).toNat < 4 := by
    rw [← pre]; exact nr
  have endUser := user
  rw [sim.state cov] at endUser
  rw [pre] at run old
  obtain ⟨_,_,lo,hi,step,state,held⟩ :=
    old.allIO ent issued num other lt (sim.covered.mp cov) endUser run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live held

end Kernel.Proofs.Direct.ChildCreate
