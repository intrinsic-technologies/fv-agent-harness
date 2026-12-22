import Kernel.Proofs.ProcessSwitchNet
import Kernel.Proofs.ProcessSwitchTableScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.SlotTable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall OutsideS)
open SlotModel.NetRow
open RunGuardCold.Fresh (FreshKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j l n k : Nat} {ip : Addr}

abbrev ToSchedule (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j l : Nat) : Prop :=
  PeerCut w e sig b (Kept 0 (traceWith e sig b j)) j l

theorem scalar (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 0 ∨ regRax (traceWith e sig b j).cpu = 1)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ToSchedule w e sig b j l := by
  obtain ⟨_,_,m,a,lo,mid,hi,_,_,keep,stop⟩ := scalarCut entry call nr lt user
  refine ⟨m,a,by omega,hi,ofHeld (keep 1 (by decide)) 0,?_⟩
  rcases stop with ⟨_,park,_⟩ | ⟨_,ready,_⟩
  · exact approachParked park
  exact approachAnswer ready

theorem fromClock (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 32)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ToSchedule w e sig b j l := by
  have visit := handlerEntry entry
  obtain ⟨_,_,path⟩ := SlotModel.ClockRow.clockTyped visit call nr
  have phys := SlotModel.ClockRow.liftCall visit call nr path
  obtain ⟨m,a,jt,tl,_,_,_,_,pos,pk,res,keep,_⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  exact ⟨m,a,by omega,tl,ofHeld (FreshKeep.held keep (show (1 : Fin 16) ≠ 0 by decide)) 0,
    approachAnswer (pk.ready pos res)⟩

theorem fromRandom (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 33)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ToSchedule w e sig b j l := by
  have visit := handlerEntry entry
  obtain ⟨_,_,path⟩ := SlotModel.RandomRow.randomTypedLocal visit call nr
  have phys := SlotModel.RandomRow.liftCall visit call nr path
  obtain ⟨m,a,jt,tl,_,_,_,_,pos,pk,res,keep,_⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  exact ⟨m,a,by omega,tl,ofHeld (FreshKeep.held keep (show (1 : Fin 16) ≠ 0 by decide)) 0,
    approachAnswer (pk.ready pos res)⟩

theorem fromRx (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 35)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ToSchedule w e sig b j l := by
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
  obtain ⟨_,ready⟩ := stop
  exact ⟨k,c,by omega,hi,ofHeld (OutsideS.held rxApart out.frame
    (show (1 : Fin 16) ≠ 0 by decide)) 0,approachAnswer ready⟩

open SlotModel.NetRow.VisitTx (Answered Dispatch dispatchPlan AtFailure)
open SlotModel.NetRow.VisitTx.Clean (Plan cpuData handlerPlan through reply)

private theorem txAnswerCut (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (steps : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1)
      (traceWith e sig b (j+1)) k c)
    (done : Answered w e sig b j k c) (lo : j+1+1 ≤ k) (hi : k ≤ l) :
    ToSchedule w e sig b j l := by
  obtain ⟨_,ready⟩ := done.stop ent call steps lo
  exact ⟨k,c,by omega,hi,ofHeld (OutsideS.held VisitTx.apart done.frame
    (show (1 : Fin 16) ≠ 0 by decide)) 0,approachAnswer ready⟩

theorem fromTx (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 34)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ToSchedule w e sig b j l := by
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
  · exact txAnswerCut ent call steps done (by omega) hi
  obtain ⟨i,a,d,body,cut⟩ := fail
  have good := through ent call queue.1 queue.2 hist (fun off => cut.up (d.down off))
  obtain ⟨_,_,teardown⟩ := VisitTx.Teardown.plan call cut (d.failedTables cut) good.1 good.2
  have cov := (steps.traced (b₀ := b) rfl entry.here.covered).1
  obtain ⟨v,y,kv,upper,after,atY,ret,_⟩ :=
    byUser teardown (fun s => s.priv) atC cov hi user
  have tailP := reply ret (SlotModel.kernelHandler call.env) d (body.trans after)
  obtain ⟨t,f,vt,tf,tail,_,_,_,ans⟩ :=
    byUser tailP (fun s => s.priv) atY (after.traced atC cov).1 upper user
  exact txAnswerCut ent call ((steps.trans after).trans tail) ans (by omega) tf

end Kernel.Proofs.Direct.ProcessSwitch.SlotTable
