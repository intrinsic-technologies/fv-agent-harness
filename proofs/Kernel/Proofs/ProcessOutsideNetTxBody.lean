import Kernel.Proofs.ProcessOutsideNetTxDoor
import Kernel.Proofs.ProcessOutsideNetTxLeaf
import Kernel.Proofs.VisitTxSendCleanQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.InodeReplay
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalPlan)
open Direct.SlotModel.NetRun.Send (Exit Untouched)
open Direct.SlotModel.NetRun.TxComplete (TxP Failed)
open Direct.SlotModel.NetRun.TxComplete.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d z root first : PlatformState} {i j k l t p h : Nat} {q : Addr}
  {f : ByteArray} {x : View}

theorem finish (handler : KernelHandler w e sig)
    (start : Started w e sig b j a p h i root)
    (dec : Budget.Decided w e sig b j p h a i root f l first k c)
    (out : Published w e sig b j p h a f k c t z) :
    Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan w e sig b (Finished w e sig b j p h a f) t z := by
  obtain ⟨m,_,_,_,_,flight⟩ := out.issued
  have five := Direct.ProcessOutside.Send.flight flight (Cq.seg handler out.ready out.kernel out.toComplete)
  obtain ⟨n,plan⟩ := RunGuardCold.Cost.bindVariable five
    (S := fun r d => Span e sig DmaRun.KernelData t z r d ∧ Finished w e sig b j p h a f r d) (by
    rintro v u ⟨⟨before,_,rd,st,_,_,y,entry,mt⟩,cur⟩
    have call := LastCall.matched entry mt
    obtain ⟨head,tail⟩ := out.indices dec.idle.rank entry mt
    obtain ⟨len,path⟩ := Phase.complete (k := v) handler rd st call.pc call.sp
      cur.live.visit.calibrated.nonzero call.fetch head
    refine ⟨len,(Direct.ProcessOutside.Send.flight cur path).weaken ?_⟩
    rintro r d ⟨⟨after,_,result⟩,last⟩
    have span := before.trans after
    obtain ⟨kp,dk,fr⟩ := pollKept span
    have firstK := start.result.result.2.2.1
    have firstD := start.result.result.2.2.2.1
    refine ⟨span.map (fun _ _ _ _ _ s => cpuData s.cpu),
      firstK.trans (dec.kept.trans (out.kept.trans kp)),
      firstD.trans (dec.data.trans (out.data.trans dk)),
      out.answer.trans (span.map fun _ _ _ _ _ s => s.answer),
      (dec.frame.mono fun _ hp => ReplyBytes.budget hp).trans
        ((out.frame.mono fun _ hp => ReplyBytes.bell hp).trans
          (fr.mono fun _ hp => ReplyBytes.poll hp)),?_⟩
    rcases result with failed | ⟨done,seen⟩
    · exact .inr ⟨m,view u,call,failed,last⟩
    · exact .inl ⟨done.ready,done.state,call.exit done,
        last.finish cur head tail done seen (pollKept after).2.2⟩)
  exact ⟨5+n,by omega,plan⟩

theorem dispatch {n : Nat} {ip : Addr}
    (ent : Direct.NetRun.DenialVisit.PhysicalEntry VisitInvariant w e sig b j 0)
    (call : SysTransition.IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 34) :
    Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalPlan
      VisitInvariant w e sig b (fun i a => Dispatch w e sig b j ip i a ∧
        Direct.NetRun.DenialVisit.AtCut VisitInvariant w e sig b j i a)
      (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨m,pos,run⟩ :=
    Kernel.Proofs.OutsideNet.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.dispatchPlan
      ent call svc nr
  exact ⟨m,pos,Resume.PlanCost.map run fun _ _ _ _ _ hit =>
    ⟨hit.1,hit.2.mono fun _ hp => Direct.ProcessOutside.Send.inside hp⟩⟩

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

outside_tx [
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.finish =>
    Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.InodeReplay.finish,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.denied =>
    Kernel.Proofs.Direct.ProcessOutside.Send.denied,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.dispatchPlan =>
    Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.InodeReplay.dispatch
] in Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.send
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.body
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.handlerPlan
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.untilStop
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.afterFailure
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.queueOf

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.InodeReplay
