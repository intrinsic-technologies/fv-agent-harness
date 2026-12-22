import Kernel.Proofs.ProcessOutsideNetTxCost
import Kernel.Proofs.VisitTxSendCleanDecision
import Kernel.Proofs.VisitTxSendMoving

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Send
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.NetRow SlotModel.NetRow.VisitTx
open SlotModel.StackOnly.HighCert (NoRxBooked)
open SlotModel.EgressRun (Holds)
open NetRun.DenialVisit (VisitInvariant PhysicalTick)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i j h p t n : Nat} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {f : ByteArray} {R : Resume.Post}

theorem booked (cur : Idle w e sig b j p h i a) (pool : Pool D J)
    (path : Resume.PlanCost e sig (NoRxBooked D J w e sig) n i a R) :
    Path e sig (PhysicalTick VisitInvariant w e sig b) n i a
      (fun k c => (Span e sig (NoRxBooked D J w e sig) i a k c ∧ i+n ≤ k ∧ R k c) ∧
        Idle w e sig b j p h k c) := by
  refine path.history.mapState cur ?_
  intro k u v o edge s old
  obtain ⟨tick,next⟩ := old.stage pool s.1
  refine ⟨⟨tick,(pool.frame s.1).mono ?_⟩,next⟩
  intro q hq
  unfold Inodes Window at hq
  unfold Low
  omega

theorem chargeStep (cur : Idle w e sig b j p h i a) (bound : f.size ≤ 1514)
    (path : Resume.PlanCost e sig (Budget.Tick w e sig) n i a R) :
    Path e sig (PhysicalTick VisitInvariant w e sig b) n i a
      (fun k c => Span e sig DmaRun.KernelData i a k c ∧ (R k c ∧ Idle w e sig b j p h k c) ∧
        Span e sig (Holds f) i a k c ∧ Span e sig (RxAnswerTick sig) i a k c ∧
        (FlowCert.DmaBacked a.cpu.external → FlowCert.DmaBacked c.cpu.external)) := by
  let both : Check := fun k u v o =>
    PhysicalTick VisitInvariant w e sig b k u v o ∧ Budget.Tick w e sig k u v o ∧ Holds f k u v o
  have run : Resume.PlanCost e sig both n i a (fun k c => R k c ∧ Idle w e sig b j p h k c) := by
    refine path.mapState cur ?_
    intro k u v o edge s old
    obtain ⟨tick,after⟩ := Budget.advance old edge s
    exact ⟨⟨tick,s,s.holds old.live.cut.boot.1 edge (old.marked.online old.up).2 bound⟩,after⟩
  have fr {k u v o} (s : Budget.Tick w e sig k u v o) :
      Frame Inodes u.cpu.external v.cpu.external := by
    apply s.1.1.1.frame.mono
    intro q hq
    unfold Inodes Window at hq
    unfold Budget.Shield Low Direct.NetRun.BudgetBytes Window
    omega
  apply (run.history.map (Q := CheckInodes (PhysicalTick VisitInvariant w e sig b))
    (fun _ _ _ _ _ s => ⟨s.1,fr s.2.1⟩)).weaken
  rintro k c ⟨span,_,post⟩
  refine ⟨span.map (fun _ _ _ _ _ s => Clean.cpuData (s.2.1.cpu cur.live.cut.boot.1)),
    post,span.map (fun _ _ _ _ _ s => s.2.2),span.map (fun _ _ _ _ _ s => s.2.1.answer),?_⟩
  intro backed
  exact span.fold (fun _ z => FlowCert.DmaBacked z.cpu.external) backed
    fun _ _ _ _ old edge s => RunService.replay_aperture edge (s.2.1.cpu cur.live.cut.boot.1).log old

theorem flight (cur : Flying w e sig b j t p h f i a)
    (path : Resume.PlanCost e sig (SlotModel.NetRun.TxComplete.Leaf.Cq.TxTick w e sig) n i a R) :
    Path e sig (PhysicalTick VisitInvariant w e sig b) n i a
      (fun k c => (Span e sig (Probe.Step w e sig b) i a k c ∧ i+n ≤ k ∧ R k c) ∧
        Flying w e sig b j t p h f k c) := by
  have steps := path.map (Q := Probe.Step w e sig b) fun _ _ _ _ edge s =>
    Probe.Step.ofTick cur.live.cut.boot.1 edge s
  refine steps.history.mapState cur ?_
  intro k u v o edge s old
  obtain ⟨tick,next⟩ := old.next edge s
  refine ⟨⟨tick,s.frame.mono ?_⟩,next⟩
  intro q hq
  refine .inr ⟨input hq,?_,?_⟩ <;> unfold Inodes Window at hq <;> unfold Window <;> omega

outside_tx [] in
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalPlan.after
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan.weaken
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan.after

end Kernel.Proofs.Direct.ProcessOutside.Send

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean

section
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition
open Direct.SlotModel.StackOnly.HighCert
open Direct.SlotModel.NetRun.Send (Fits)
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n h p : Nat} {ip : Addr}

theorem _root_.Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.copy
    (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (init : AtCut VisitInvariant w e sig b j i a)
    (cut : CallCut e sig b (j+1) (traceWith e sig b (j+1)))
    (stop : ¬ Early (view a)) :
    Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan w e sig b
      (fun k c => Quiet (obsWith e sig b) j k ∧ ∃ p h, Started w e sig b j a p h k c) i a := by
  have online : ¬ offline (view a) := fun off => stop (.inl off)
  have fit : Fits (view a).regs[2] := Classical.byContradiction fun bad => stop (.inr bad)
  have up := rxOnline (c := a) (.refl _) online
  obtain ⟨p,h,rank,mark,bar,regs⟩ := d.controller ent call cut up
  have pre : Idle w e sig b j p h i a := ⟨d.live ent init,up,rank,mark,bar,regs⟩
  obtain ⟨_,_,atD,_,_,_,_,_,args,_⟩ := d.route
  have net := args.netCall atD.origin d.request.2.2.1
  have ready := d.memory.high d.selected ent.src.resources.dma
  obtain ⟨cost,path⟩ := txVisitBooked (kernelHandler call.env) ready d.selected.kernel
    (mark.online up).2 d.service (args.tx nr) net online fit (d.layout ent)
    (d.selected.image.slots 0) (d.selected.memory.slots 0) ready.aperture (.refl _) (.refl _)
  have pool := Pool.copy (x := view a) fit
  refine ⟨17 + (cost + branchCost (view a)),by omega,
    Resume.PlanCost.weaken (Direct.ProcessOutside.Send.booked pre pool path) ?_⟩
  rintro k c ⟨⟨span,_,post⟩,after⟩
  have prefixPath := d.path.map (Q := RxAnswerTick sig)
    fun _ _ _ _ edge st => rxPrefixAnswer ent.here.boot.1 edge st
  refine ⟨bookedData span,?_,p,h,after,prefixPath.trans (pool.answers span),post,copyFrame fit post,fit,?_⟩
  · intro t lo hi
    by_cases prior : t < i
    · exact d.quiet ent t lo prior
    have step := (span.traced init.actual init.covered).2.2 t (by omega) hi
    unfold Tx.txDoorbellWrites
    rw [step.1.1.trace.trace.quiet.1.2.2]
    rfl
  rcases d.copyResult post with bad | ⟨f,src⟩
  · exact .inl bad
  · exact .inr ⟨f,src,copySettings fit post (d.settings ent call online)⟩
end

section
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Direct.NetRun.DenialVisit
open Direct.SlotModel.StackOnly.HighCert (skipBooked)
open Direct.SlotModel.NetRun.Send (Fits)
open Direct.SlotModel.EgressRun (Payload)
open Direct.SlotModel.EgressRun.Filter (Arguments Settings addresses)
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k n p h : Nat} {f : ByteArray}
  {x y : View} {cfg : FilterConfig} {Q : View → Prop}

theorem _root_.Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.filterPlan
    (cur : Idle w e sig b j p h i a)
    (src : Source (traceWith e sig b) j d a f)
    (fit : Fits (view d).regs[2]) (pos : 0 < n)
    (path : Resume.PlanCost e sig (FilterTick w e sig) n i a
      (fun _ c => HighCert.KernelResult Payload w e a
        (Mac.Returned (effectiveCfg pin w.deviceMac) f (view a)) c)) :
    Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan w e sig b (fun k c =>
      Idle w e sig b j p h k c ∧ Verdict w e sig b i a (view d) f k c) i a := by
  refine ⟨n,pos,Resume.PlanCost.weaken (Direct.ProcessOutside.Send.booked cur Pool.filter path) ?_⟩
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
end

section
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.EgressRun (Holds Decision Point Filtered decisionCost)
open Direct.NetRun (BudgetBytes)
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalTick PhysicalPlan)
open Direct.SlotModel.NetRun.Send (Caller)
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d root : PlatformState} {i j k h p l n : Nat} {f : ByteArray}
  {x y : View} {Q : Resume.Post}

theorem _root_.Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.decision
    (handler : KernelHandler w e sig)
    (start : Started w e sig b j a p h i root)
    (src : Source (traceWith e sig b) j a root f)
    (cur : Idle w e sig b j p h l d)
    (pre : Verdict w e sig b i root (view a) f l d) :
    Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan w e sig b
      (Budget.Decided w e sig b j p h a i root f l d) l d := by
  obtain ⟨y,point,filter,caller⟩ := pre.out
  have now : Budget.Cursor w e sig b root y l d := ⟨point,pre.kernel,pre.data⟩
  have run := now.decision (s := 0x123fef0) handler filter.pc caller.sp ⟨by decide,by decide⟩
  have bound : f.size ≤ 1514 := src.len ▸ start.fit.2
  refine ⟨decisionCost y 0x123fef0,by unfold decisionCost; omega,
    Resume.PlanCost.weaken (Direct.ProcessOutside.Send.chargeStep cur bound run) ?_⟩
  rintro k c ⟨hist,⟨⟨result,ready,kernel,kept,data⟩,idle⟩,held,answer,dma⟩
  have high : HighCert.Ready w e c := by
    refine ⟨ready,?_,dma pre.ready.aperture⟩
    rw [kept.root]
    exact start.result.result.1.root.frame kept.tables
  have keep : Frame Budget.Keep a.cpu.external d.cpu.external :=
    (start.frame.trans pre.frame).mono fun _ hp => hp.1
  exact ⟨hist,idle,high,kernel,kept,data,start.answer.trans (pre.answer.trans answer),
    keep.trans (Budget.decisionFrame point result),pre.held.trans held,pre.before,y,point,filter,caller,result⟩
end

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

copy_replay Kernel.Proofs.OutsideTx [] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.filterRun
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.charge
