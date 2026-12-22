import Kernel.Proofs.EgressRunBoot
import Kernel.Proofs.EgressRunCq

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {o : StepObs} {i j k : Nat} {d z : Ena.Device}

theorem published_succ (o : TraceEvents) (k : Nat) :
    Tx.publishedCount o (k+1) = Tx.publishedCount o k + (Tx.txDoorbellWrites (o k)).length := by
  simp [Tx.publishedCount,prefixEventCount,prefixEvents,List.range_succ]

theorem emitted_succ (o : TraceEvents) (k : Nat) :
    Tx.emittedCount o (k+1) = Tx.emittedCount o k + (o k).txFrames.length := by
  simp [Tx.emittedCount,prefixEventCount,prefixEvents,List.range_succ]

theorem Unposted.async (h : Unposted d) (after : DmaRun.RxFrame d z) : Unposted z := by
  have tail : z.ctrl.txTail = d.ctrl.txTail := congrArg (fun u => u.ctrl.txTail) after.same
  have pending : z.ctrl.txPending = d.ctrl.txPending :=
    congrArg (fun u => u.ctrl.txPending) after.same
  have count : z.ctrl.txCompleted = d.ctrl.txCompleted :=
    congrArg (fun u => u.ctrl.txCompleted) after.same
  have queue := congrArg Ena.Device.tx after.same
  change z.tx = d.tx at queue
  unfold Unposted
  rw [tail,pending,count,queue]
  exact h

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Unposted.retire (h : Unposted a.nic.dev)
    (e : PlatformEnv) (t : BusCpu) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (quiet : Tx.txDoorbellWrites (complete e a t).2 = []) :
    let out := complete e a t
    Unposted out.1.nic.dev ∧ out.2.txFrames = [] ∧
      CqStep a.nic.dev out.1.nic.dev out.2.deviceJournal := by
  let u := e.nicInput a.stepNum
  let stage := prepared a.nic.cfg a.nic.dev t.external.ram u
  let io := applyBar0Writes a.nic.cfg a.nic.dev t.external.ram u
  have skip (x : MmioWriteEvent) (hx : x ∈ barEvents a.nic.cfg t.external.ram) :
      x.offset ≠ Reg.txSqDb := by
    intro eq
    have hit : x ∈ Tx.txDoorbellWrites (complete e a t).2 :=
      List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr eq⟩
    rw [quiet] at hit
    contradiction
  obtain ⟨st,empty⟩ := h.prepare u skip
  have same : io.nic = stage.nic := by
    change (serviceTx stage u).nic = stage.nic
    have nt : stage.nic.ctrl.txTail = none := st.1
    have np : stage.nic.ctrl.txPending = [] := st.2.1
    simp only [serviceTx,nt,completeTx,np]
  have io_pre : Unposted io.nic := same.symm ▸ st
  have async := RunService.async a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) u
  have recv : DmaRun.RxFrame io.nic (deliverAsyncRx a.nic.cfg io.nic io.ram
      (e.rxFrames a.stepNum) u).nic := by
    have core := congrArg DmaRun.core async.other
    refine ⟨core,?_⟩
    intro q hq
    obtain ⟨j,_,eq⟩ := async.queue q hq
    exact ⟨j,eq⟩
  exact ⟨io_pre.async recv,
    no_tail u st.1,cq_retire e a t dma (by rw [h.2.2.1]; exact Nat.zero_le _) empty⟩

structure BeforeTx (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (a : PlatformState) : Prop where
  cover : CoveredPrefix e sig b k
  state : traceWith e sig b k = a
  idle : Unposted a.nic.dev
  publications : Tx.publishedCount (obsWith e sig b) k = 0
  emissions : Tx.emittedCount (obsWith e sig b) k = 0
  cq : CqHistory (traceWith e sig b) (obsWith e sig b) k

theorem BeforeTx.boot (hb : Booted pin w e b) (sig : SignalSchedule) : BeforeTx e sig b 0 b := by
  refine ⟨covered_zero,rfl,?_,rfl,rfl,.init⟩
  rw [(Service.boot hb).idle]
  exact ⟨rfl,rfl,rfl,by intro q eq; cases eq⟩

def QuietTx : Check := fun _ _ _ o => Tx.txDoorbellWrites o = []

theorem BeforeTx.edge (pre : BeforeTx e sig b k a) (hb : Booted pin w e b)
    (step : Edge e sig k a c o) (quiet : QuietTx k a c o) :
    o.txFrames = [] ∧ BeforeTx e sig b (k+1) c := by
  obtain ⟨cov,state,obs⟩ := step.actual pre.state pre.cover
  have raised := (raised_fields (sig k) a).1
  have dma : (raiseSignal (sig k) a).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [raised,← pre.state,RunIngress.trace_cfg]
    exact (entry hb).dma
  have idle : Unposted (raiseSignal (sig k) a).nic.dev := raised.symm ▸ pre.idle
  obtain ⟨t,_,rfl,rfl⟩ := retired_iff.mp step
  obtain ⟨next,silent,cq⟩ := idle.retire e t dma quiet
  refine ⟨silent,cov,state,next,?_,?_,pre.cq.next ?_⟩
  · unfold QuietTx at quiet
    rw [published_succ,obs,quiet,pre.publications]
    rfl
  · rw [emitted_succ,obs,silent,pre.emissions]
    rfl
  · rw [pre.state,state,obs,← raised]
    exact cq

theorem BeforeTx.span (pre : BeforeTx e sig b i a) (hb : Booted pin w e b)
    (path : Span e sig QuietTx i a j c) : BeforeTx e sig b j c :=
  path.fold (BeforeTx e sig b) pre (fun _ _ _ _ old step quiet => (old.edge hb step quiet).2)

theorem BeforeTx.authority (pre : BeforeTx e sig b k a) (hb : Booted pin w e b)
    (step : Edge e sig k a c o) (quiet : QuietTx k a c o) (covered : Nat → Prop) :
    Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w (traceWith e sig b) (obsWith e sig b) k covered := by
  have silent := (pre.edge hb step quiet).1
  have obs := (step.actual pre.state pre.cover).2.2
  exact ⟨fun ne => (ne (by rw [obs]; exact quiet)).elim,fun ne => (ne (by rw [obs,silent])).elim⟩

end Kernel.Proofs.Direct.EgressRun
