import Kernel.Proofs.ProcessTxBody
import Kernel.Proofs.ProcessSwitchBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall ScheduledAnswer)
open Direct.Assembly.Slice (UserResources)
open Direct.ProcessSwitch (byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n l m : Nat} {ip r : Addr}

theorem readyWith (ans : Answered w e sig b j k c)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) k c)
    (len : j+1+1 ≤ k)
    (exactValue : ScheduledAnswer w e (traceWith e sig b) j 0 r c) :
    RunGuardCold.AnswerReady w e sig b (UserResources w) 0 r k c := by
  obtain ⟨v,ready⟩ := ans.stop ent call path len
  obtain ⟨x,stored⟩ := ready.words
  have eq : v = r := stored.result.read.symm.trans exactValue.answer.words.result.read
  exact eq ▸ ready

def Submitted (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (j m : Nat) : Prop :=
  ∃ k, j < k ∧ k ≤ m ∧ OnePost (obsWith e sig b) j k

def Decision (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j m : Nat) (x : PlatformState) (r : Addr) : Prop :=
  (Quiet (obsWith e sig b) j m ∧ 1514 < r.toNat) ∨
  (Submitted e sig b j m ∧ (r = regRsi (traceWith e sig b j).cpu ∨ Tx.nicOffline FsRun.lm x))

theorem scheduled (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (queue : LiveQueue e sig b j (traceWith e sig b j))
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m x r, j < m ∧ m ≤ l ∧ traceWith e sig b m = x ∧
      ScheduledAnswer w e (traceWith e sig b) j 0 r x ∧
      RunGuardCold.AnswerReady w e sig b (UserResources w) 0 r m x ∧
      Decision e sig b j m x r := by
  have base := ent.backedVisit.forgetBacking
  obtain ⟨cost,pos,dispatch⟩ := dispatchPlan base call svc nr
  obtain ⟨i,a,ji,il,pre,_,d,init⟩ :=
    byUser dispatch (fun edge => edge.priv) rfl ent.here.covered lt user
  obtain ⟨len,_,run⟩ := bodyDetailed d ent call nr init queue.1
  obtain ⟨k,c,ik,kl,path,_,hist,out⟩ :=
    byUser run (fun edge => edge.priv) init.actual init.covered il user
  have cur := base.cut (pre.trans path)
  rcases out with ⟨ret,choice⟩ | ⟨fail,posted⟩
  · have replyPlan := replyDetailed ret (kernelHandler call.env) d path
    obtain ⟨m,x,km,ml,post,actual,_,_,ans,sa,leaf⟩ :=
      byUser replyPlan (fun edge => edge.priv) cur.actual cur.covered kl user
    refine ⟨m,x,_,by omega,ml,actual,sa,
      readyWith ans ent call ((pre.trans path).trans post) (by omega) sa,?_⟩
    rcases choice with ⟨quiet,err⟩ | ⟨posted,ok⟩
    · exact .inl ⟨quiet.leaves cur leaf,err⟩
    obtain ⟨_,_,_,_,_,_,_,_,args,_⟩ := d.route
    exact .inr ⟨⟨k,by omega,by omega,posted⟩,.inl (ok.trans args.second)⟩
  · have first : Span e sig DmaRun.KernelData (j+1) (traceWith e sig b (j+1)) i a :=
      (rxPrefixGuarded b ent.here.boot.1 d.path).map fun _ _ _ _ _ s => cpuData s
    have good := through ent call queue.1 queue.2 (first.trans hist)
      (fun off => fail.up (d.down off))
    obtain ⟨_,_,teardown⟩ := Teardown.plan call fail (d.failedTables fail) good.1 good.2
    obtain ⟨v,y,kv,vl,steps,_,ret,off⟩ :=
      byUser teardown (fun edge => edge.priv) cur.actual cur.covered kl user
    have endCut := base.cut ((pre.trans path).trans steps)
    have replyPlan := replyDetailed ret (kernelHandler call.env) d (path.trans steps)
    obtain ⟨m,x,vm,ml,post,actual,_,down,ans,sa,_⟩ :=
      byUser replyPlan (fun edge => edge.priv) endCut.actual endCut.covered vl user
    exact ⟨m,x,_,by omega,ml,actual,sa,
      readyWith ans ent call (((pre.trans path).trans steps).trans post) (by omega) sa,
      .inr ⟨⟨k,by omega,by omega,posted⟩,.inr (down off)⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
