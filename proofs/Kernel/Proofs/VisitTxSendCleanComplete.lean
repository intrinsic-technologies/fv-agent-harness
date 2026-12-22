import Kernel.Proofs.VisitTxSendCleanDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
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
    Plan w e sig b (Finished w e sig b j p h a f) t z := by
  obtain ⟨m,_,_,_,_,flight⟩ := out.issued
  have five := flight.plan (Cq.seg handler out.ready out.kernel out.toComplete)
  obtain ⟨n,plan⟩ := RunGuardCold.Cost.bindVariable five
    (S := fun r d => Span e sig DmaRun.KernelData t z r d ∧ Finished w e sig b j p h a f r d) (by
    rintro v u ⟨⟨before,_,rd,st,_,_,y,entry,mt⟩,cur⟩
    have call := LastCall.matched entry mt
    obtain ⟨head,tail⟩ := out.indices dec.idle.rank entry mt
    obtain ⟨len,path⟩ := Phase.complete (k := v) handler rd st call.pc call.sp
      cur.live.visit.calibrated.nonzero call.fetch head
    refine ⟨len,(cur.plan path).weaken ?_⟩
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

theorem send (handler : KernelHandler w e sig) (sel : SlotModel.Selected w e 0 a)
    (start : Started w e sig b j a p h i root)
    (src : Source (traceWith e sig b) j a root f)
    (quiet : Quiet (obsWith e sig b) j i)
    (dec : Budget.Decided w e sig b j p h a i root f l first k c)
    (pc : c.cpu.RIP = 0x209534) (nz : regRax c.cpu ≠ 0) :
    Plan w e sig b (Finished w e sig b j p h a f) k c := by
  have posting : Plan w e sig b (Published w e sig b j p h a f k c) k c := by
    obtain ⟨n,pos,path⟩ := publish handler sel start src quiet dec pc nz
    exact ⟨n,pos,path.weaken fun out => ⟨postedData out,out⟩⟩
  exact posting.after fun out => finish handler start dec out

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
