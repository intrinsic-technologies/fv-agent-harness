import Kernel.Proofs.ChildCreatePeerWait
import Kernel.Proofs.ProcessSwitchPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall PollTickX PollTickS)
open SlotModel.Borrow.Poll (Stage PollExit pollJ Stack retryPollKept_tables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem childPollTables (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 30) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b)
      cost (j+1) (traceWith e sig b (j+1)) (fun t z => j+1+cost ≤ t ∧
        RepliedW w e sig b j i ip t z ∧
        Frame FsRun.TableBytes (traceWith e sig b j).cpu.external z.cpu.external) := by
  obtain ⟨c0,first⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => routedPoll o nr
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable first.history
    (S := fun t z => RepliedW w e sig b j i ip t z ∧
      Frame FsRun.TableBytes (traceWith e sig b j).cpu.external z.cpu.external) (by
    rintro l h ⟨span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have cut := entry.cut span
    obtain ⟨dev,reg⟩ := VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    rw [nr] at req hd
    have start := prepare entry.src call cut hm pre ent hist rd kc kp fresh hd mt
    have body : ∃ nb, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) nb l h
        (fun t z => Span e sig (PollTickX w e sig b (pollJ i)) l h t z ∧
          Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h))) t z) := by
      by_cases zero : i = 0
      · subst i
        obtain ⟨nb,plan⟩ := serviceBody (sig := sig) (l := l) b call.env cut.boot.1 start
        exact ⟨nb,physicalBody entry.src cut dev reg start.trap req plan
          (fun hit => hit) (fun ne => (ne rfl).elim)⟩
      obtain ⟨nb,plan⟩ := nonzeroBody (sig := sig) (l := l) b call.env cut.boot.1 start zero
      refine ⟨nb,physicalBody entry.src cut dev reg start.trap req plan (fun hit => hit.drop) ?_⟩
      intro _ u edge hit back
      exact PollTickS.access cut.boot edge hit back
    obtain ⟨nb,plan⟩ := body
    refine ⟨nb,plan.weaken ?_⟩
    rintro t z ⟨ticks,stage⟩
    have stack : Stack 0x123ff18 := ⟨by decide,by decide⟩
    have kept := (freshEnd rd.world kc (ticks.map fun _ _ _ _ _ hit => hit.drop) stage).2
    have preTables : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
      ent.frame.mono fun _ hp => hp.records.input
    have front : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
      (toEntry fresh hd mt).mono fun _ hp => ⟨hp.records.input,hp.call i⟩
    exact ⟨replyOf entry.src call pre ent hist rd kc kp dk fresh hd mt ticks stage,
      (preTables.trans front).trans (kept.mono fun _ hp => retryPollKept_tables stack hp)⟩)
  exact ⟨c0+183+m,by omega,path.history.weaken fun out => ⟨out.2.1,out.2.2⟩⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll

namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (RetryNumber)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open ProcessSwitch (byUser Approach approachAnswer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j l n : Nat} {i q : Fin 16} {ip : Addr}

private theorem pollReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 30) (other : i ≠ 1)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b j) q) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
  have physical : PhysicalEntry VisitInvariant w e sig b j i :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      entry).backedVisit.forgetBacking
  obtain ⟨_,pos,plan⟩ := Fresh.VisitPoll.childPollTables physical call nr
  obtain ⟨t,c,long,hi,path,actual,_,rp,tables⟩ :=
    byUser plan (fun step => step.priv) rfl entry.here.covered lt user
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨_,a,_,ent,_,_,keep,_,_,_,_⟩ := rp.route
  have atC := (path.traced (b₀ := b) rfl entry.here.covered).1
  have frame : Frame (Fresh.FreshKeepW i) (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1.1).trans keep
  have state := (workerGuard (Fresh.FreshKeepW.guards frame)).trans run
  have held := old.tables (y := c) tables
  by_cases block : (view c).regs[0] = kBlock
  · have ready := rp.blocked entry.here entry.src chk call pos long
      (by rw [nr]; unfold RetryNumber; decide) block
    exact blockedPeer ready other (by omega) hi user state held
  have ans := Fresh.VisitWrite.replyPlan (sig := sig) (l := t) call.env rp.reply rp.top
    rp.state block rp.ready rp.kernel
  obtain ⟨m,d,lo,upper,_,_,out⟩ :=
    byUser ans (fun s => s.1.1.kernel.priv.1) actual atC hi user
  obtain ⟨⟨r,ready⟩,_⟩ := Fresh.VisitPoll.answerStop physical call nr rp pos long out
  have files := out.1.fold (fun _ y => Frame Registry.fileBytes c.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ tick => prev.trans (tick.1.frame.mono Fresh.kept_files)
  obtain ⟨_,_,_,_,_,_,z,_,tram,mt⟩ := out
  have tail := Fresh.VisitWrite.replyKeep tram mt
  have last := workerGuard (Fresh.FreshKeep.guards tail)
  exact ⟨m,d,by omega,upper,approachAnswer ready,last.trans state,
    (PreservedTables.files (x := c) (y := d) files).2 q held⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.pollVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 30) (other : p ≠ 1)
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
  obtain ⟨_,_,lo,hi,step,state,held⟩ := pollReply ent issued (BitVec.eq_of_toNat_eq nr)
    other lt stop run old
  exact Exclusive.throughApproach keep step state lo hi cov user gap live held

end Kernel.Proofs.Direct.ChildCreate
