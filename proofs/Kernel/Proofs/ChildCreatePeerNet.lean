import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchNet
import Kernel.Proofs.VisitTokenFiles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open ProcessSwitch (Approach approachAnswer handlerEntry byUser)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall ScheduledAnswer)
open SlotModel.NetRow
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {i : Fin 16} {j l n k : Nat} {ip : Addr}

private abbrev ServiceReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j l : Nat) : Prop :=
  ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
    Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
    Frame FsRun.TableBytes (traceWith e sig b j).cpu.external d.cpu.external

private theorem networkReply (stop : AnswerStop w e sig b j 0 k c)
    (answer : ∃ r, ScheduledAnswer w e (traceWith e sig b) j 0 r c)
    (keep : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external c.cpu.external)
    (lo : j < k) (hi : k ≤ l) : ServiceReply w e sig b j l := by
  obtain ⟨_,ans⟩ := answer
  obtain ⟨_,ready⟩ := stop
  exact ⟨k,c,lo,hi,approachAnswer ready,ans.roles,keep⟩

private theorem tokenReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 36)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ServiceReply w e sig b j l := by
  obtain rfl := serviceSlot entry.src svc
  obtain ⟨_,plan⟩ := ProcessFiles.Token.plan entry call nr svc
  obtain ⟨k,c,lo,hi,_,_,out⟩ := byUser plan (fun s => s.priv) rfl entry.here.covered lt user
  obtain ⟨_,ready⟩ := out.stop
  exact ⟨k,c,by omega,hi,approachAnswer ready,out.roles,
    out.records.mono fun _ hp => ⟨hp.records,hp.call 0⟩⟩

private theorem rxReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 35)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ServiceReply w e sig b j l := by
  obtain rfl := serviceSlot entry.src svc
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have res : RxResident e sig b j (traceWith e sig b j) := by
    intro up
    obtain ⟨_,h,_,managed⟩ := queue.1 up
    exact ⟨h,managed.toMarked.toBetween.toResident⟩
  obtain ⟨_,_,plan⟩ := rxAnswerPlanGuard (handlerEntry entry) call svc nr
    (rxCallCutOfEntry ent call res)
  obtain ⟨k,c,lo,hi,_,_,out,stop⟩ :=
    byUser plan (fun s => s.1.1.priv) rfl entry.here.covered lt user
  exact networkReply stop out.answer
    (out.frame.mono fun _ hp => rxRecord hp.records (hp.call 0))
    (by omega) hi

open SlotModel.NetRow.VisitTx (Answered Dispatch dispatchPlan AtFailure)
open SlotModel.NetRow.VisitTx.Clean (Plan cpuData handlerPlan through reply)

private theorem sendReply (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (steps : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1)
      (traceWith e sig b (j+1)) k c)
    (done : Answered w e sig b j k c) (lo : j+1+1 ≤ k) (hi : k ≤ l) :
    ServiceReply w e sig b j l := by
  exact networkReply (done.stop ent call steps lo) done.answer
    (done.frame.mono fun _ hp => VisitTx.keepRecord hp.records (hp.call 0)) (by omega) hi

private theorem txReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 34)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ServiceReply w e sig b j l := by
  obtain rfl := serviceSlot entry.src svc
  have ent := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have head : Plan w e sig b (fun i a =>
      Dispatch w e sig b j ip i a ∧ AtCut VisitInvariant w e sig b j i a)
      (j+1) (traceWith e sig b (j+1)) := by
    obtain ⟨m,pos,path⟩ := dispatchPlan (handlerEntry entry) call svc nr
    refine ⟨m,pos,path.weaken ?_⟩
    intro i a out
    have cpu := rxPrefixGuarded b ent.here.boot.1 out.1.path
    exact ⟨cpu.map (fun _ _ _ _ _ s => cpuData s),out⟩
  have joined : Plan w e sig b (fun k c =>
      Answered w e sig b j k c ∨ AtFailure w e sig b j ip k c)
      (j+1) (traceWith e sig b (j+1)) :=
    head.after fun out => handlerPlan out.1 ent call nr out.2 queue.1
  obtain ⟨_,pos,path⟩ := joined
  obtain ⟨k,c,lo,hi,steps,atC,hist,done | fail⟩ :=
    byUser path (fun s => s.priv) rfl entry.here.covered lt user
  · exact sendReply ent call steps done (by omega) hi
  obtain ⟨i,a,d,body,cut⟩ := fail
  have good := through ent call queue.1 queue.2 hist (fun off => cut.up (d.down off))
  obtain ⟨_,_,teardown⟩ := VisitTx.Teardown.plan call cut (d.failedTables cut) good.1 good.2
  have cov := (steps.traced (b₀ := b) rfl entry.here.covered).1
  obtain ⟨v,y,kv,upper,after,atY,ret,_⟩ :=
    byUser teardown (fun s => s.priv) atC cov hi user
  have tailP := reply ret (SlotModel.kernelHandler call.env) d (body.trans after)
  obtain ⟨t,f,vt,tf,tail,_,_,_,ans⟩ :=
    byUser tailP (fun s => s.priv) atY (after.traced atC cov).1 upper user
  exact sendReply ent call ((steps.trans after).trans tail) ans (by omega) tf

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.serviceVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : ((traceWith e sig b d).cpu.GPR[0].toNat = 34 ∨
      (traceWith e sig b d).cpu.GPR[0].toNat = 35) ∨ (traceWith e sig b d).cpu.GPR[0].toNat = 36)
    (svc : Transport.service KernelLinkMap.pinned (Checked.Execution.traceWith e sig b) d)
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
  have reply : ServiceReply w e sig b d j := by
    rcases nr with (tx | rx) | token
    · exact txReply ent issued (BitVec.eq_of_toNat_eq tx) svc lt stop
    · exact rxReply ent issued (BitVec.eq_of_toNat_eq rx) svc lt stop
    exact tokenReply ent issued (BitVec.eq_of_toNat_eq token) svc lt stop
  obtain ⟨_,x,lo,hi,step,roles,kept⟩ := reply
  have state : stateWord x.cpu.external 1 = 1 :=
    (roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (old.tables kept)

end Kernel.Proofs.Direct.ChildCreate
