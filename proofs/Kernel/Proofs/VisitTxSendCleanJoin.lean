import Kernel.Proofs.VisitTxSendCleanBody
import Kernel.Proofs.VisitTxSendCleanReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr}

def LiveQueue (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (c : PlatformState) : Prop :=
  QueueCut e sig b k c ∧ (¬ Tx.nicOffline FsRun.lm c → Good c)

def Closed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) : Resume.Post :=
  fun k c => AnswerStop w e sig b j 0 k c ∧ Transfer (traceWith e sig b) j k ∧
    RunGuardCold.ParkLocal (traceWith e sig b) k c ∧ LiveQueue e sig b k c

theorem close (stop : Stop w e sig b j k c) (ok : ¬ Tx.nicOffline FsRun.lm c → Good c) :
    Closed w e sig b j k c :=
  ⟨stop.1,stop.2.1,stop.2.2.1,stop.2.2.2,ok⟩

theorem handlerPlan (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (init : AtCut VisitInvariant w e sig b j i a)
    (queue : QueueCut e sig b j (traceWith e sig b j)) :
    Plan w e sig b (fun k c =>
      Answered w e sig b j k c ∨ AtFailure w e sig b j ip k c) i a := by
  obtain ⟨m,pos,path⟩ := body d ent call nr init queue
  obtain ⟨len,plan⟩ := RunGuardCold.Cost.bindVariable path.history
    (S := fun k c => Span e sig DmaRun.KernelData i a k c ∧
      (Answered w e sig b j k c ∨ AtFailure w e sig b j ip k c)) (by
      rintro k c ⟨steps,_,hist,(ret|failed)⟩
      · exact ⟨14,(reply ret (kernelHandler call.env) d steps).weaken fun ans =>
          ⟨hist.trans ans.1,.inl ans.2.2⟩⟩
      · exact ⟨0,.here ⟨hist,.inr ⟨i,a,d,steps,failed⟩⟩⟩)
  exact ⟨m+len,by omega,plan⟩

theorem untilStop (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (queue : LiveQueue e sig b j (traceWith e sig b j)) :
    PhysicalPlan VisitInvariant w e sig b (fun k c =>
      Closed w e sig b j k c ∨ (AtFailure w e sig b j ip k c ∧ Good c))
      (j+1) (traceWith e sig b (j+1)) := by
  have head : Plan w e sig b (fun i a =>
      Dispatch w e sig b j ip i a ∧ AtCut VisitInvariant w e sig b j i a)
      (j+1) (traceWith e sig b (j+1)) := by
    obtain ⟨m,pos,path⟩ := dispatchPlan ent.backedVisit.forgetBacking call svc nr
    refine ⟨m,pos,path.weaken ?_⟩
    intro i a out
    have cpu := rxPrefixGuarded b ent.here.boot.1 out.1.path
    exact ⟨cpu.map (fun _ _ _ _ _ s => cpuData s),out⟩
  have joined : Plan w e sig b (fun k c =>
      Answered w e sig b j k c ∨ AtFailure w e sig b j ip k c)
      (j+1) (traceWith e sig b (j+1)) :=
    head.after fun out => handlerPlan out.1 ent call nr out.2 queue.1
  obtain ⟨m,pos,path⟩ := joined
  refine ⟨m,pos,path.history.weaken ?_⟩
  rintro k c ⟨steps,len,hist,(done|fail)⟩
  · exact .inl (close (done.close ent call svc steps (by omega)) fun up =>
      through ent call queue.1 queue.2 hist fun off => up (done.down off))
  · refine .inr ⟨fail,through ent call queue.1 queue.2 hist ?_⟩
    obtain ⟨_,_,d,_,cut⟩ := fail
    exact fun off => cut.up (d.down off)

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
