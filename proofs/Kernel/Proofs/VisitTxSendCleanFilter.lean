import Kernel.Proofs.VisitTxSendCleanCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Direct.NetRun.DenialVisit
open Direct.SlotModel.StackOnly.HighCert (skipBooked)
open Direct.SlotModel.NetRun.Send (Fits)
open Direct.SlotModel.EgressRun (Payload)
open Direct.SlotModel.EgressRun.Filter (Arguments Settings addresses)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k n p h : Nat} {f : ByteArray}
  {x y : View} {cfg : FilterConfig} {Q : View → Prop}

theorem filterPlan (cur : Idle w e sig b j p h i a) (src : Source (traceWith e sig b) j d a f)
    (fit : Fits (view d).regs[2]) (pos : 0 < n)
    (path : Resume.PlanCost e sig (FilterTick w e sig) n i a
      (fun _ c => HighCert.KernelResult Payload w e a
        (Mac.Returned (effectiveCfg pin w.deviceMac) f (view a)) c)) :
    Plan w e sig b (fun k c =>
      Idle w e sig b j p h k c ∧ Verdict w e sig b i a (view d) f k c) i a := by
  refine ⟨n,pos,(cur.booked Pool.filter path).weaken ?_⟩
  rintro k c ⟨⟨span,time,ready,kernel,kept,data,t,out,mt,_⟩,post⟩
  have bound : f.size ≤ 1514 := src.len ▸ fit.2
  refine ⟨bookedData span,post,by omega,?_,Pool.filter.answers span,?_,ready,kernel,data,t,
    ⟨ready.toReady,kernel.segments,kept,post.live.cut.actual,post.live.cut.covered,mt.direct⟩,
    out.filtered,out.caller src.caller⟩
  · exact cur.filterHolds span bound
  · have last : Frame CopyKeep t.ram (view c).ram := mt.direct.mem.mono fun _ hp => hp.1
    refine Frame.trans (out.frame.mono ?_) last
    rintro q ⟨_,miss⟩
    unfold Window at miss ⊢
    omega

theorem filterRun (start : Started w e sig b j a p h i c)
    (handler : KernelHandler w e sig)
    (src : Source (traceWith e sig b) j a c f)
    (cfg : Settings c.cpu.external (effectiveCfg pin w.deviceMac)) :
    Plan w e sig b (fun k d =>
      Idle w e sig b j p h k d ∧ Verdict w e sig b i c (view a) f k d) i c := by
  obtain ⟨ready,kernel,_⟩ := start.result.result
  have size : 54 ≤ f.size ∧ f.size ≤ 1514 := src.len ▸ start.fit
  obtain ⟨n,path⟩ := filterStart handler packetReads filterBody ready kernel
    (start.idle.marked.online start.idle.up).2 src.call size cfg src.caller.sp
  exact filterPlan start.idle src start.fit (by omega : 0 < 4+n) path

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
