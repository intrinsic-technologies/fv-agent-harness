import Kernel.Proofs.EgressRunIdleRank
import Kernel.Proofs.EgressRunSource
import Kernel.Proofs.EgressRunTxService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure InFlight (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j p : Nat) (f : ByteArray) (k : Nat) (x : PlatformState) : Prop where
  actual : traceWith e sig b k = x
  cover : CoveredPrefix e sig b k
  idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k
  origin : Submitted w (traceWith e sig b) (obsWith e sig b) j p f k
  earlier : j < k
  ring : CqRing x.nic.dev x.cpu.external
  posted : Tx.publishedCount (obsWith e sig b) k = p+1
  phase : OnTx x.nic.dev p (Tx.emittedCount (obsWith e sig b) k)
  receiver : ∃ h, RunService.Active e sig b h [] k x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k j p : Nat} {f : ByteArray} {u : BusCpu} {r : StepObs}

theorem Submitted.tick {h : Nat}
    (a : Submitted w (traceWith e sig b) (obsWith e sig b) j p f k)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k)
    (ring : CqRing (traceWith e sig b k).nic.dev (traceWith e sig b k).cpu.external)
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (step : BusStep e (steppedWith e sig b k) u)
    (cpu : RunService.CpuDma e sig k (traceWith e sig b k))
    (active : RunService.Active e sig b h [] k (traceWith e sig b k))
    (reg : RegisterStep e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (events : ∀ event ∈ (obsWith e sig b k).mmioWrites, event.offset = Reg.txSqDb)
    (posted : Tx.publishedCount (obsWith e sig b) (k+1) = p+1)
    (ready : let z := steppedWith e sig b k
             OnTx (prepared z.nic.cfg z.nic.dev u.external.ram (e.nicInput z.stepNum)).nic
               p (Tx.emittedCount (obsWith e sig b) k)) :
    InFlight w e sig b j p f (k+1) (traceWith e sig b (k+1)) ∧
      Emission (Tx.emittedCount (obsWith e sig b) k) p f (obsWith e sig b k).txFrames ∧
      (traceWith e sig b k).nic.dev.ctrl.txCompleted ≤
        (traceWith e sig b (k+1)).nic.dev.ctrl.txCompleted ∧
      RunIngress.ServiceAt e (steppedWith e sig b k) := by
  let z := steppedWith e sig b k
  let i := e.nicInput z.stepNum
  let stage := prepared z.nic.cfg z.nic.dev u.external.ram i
  have same : z.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have ram : z.cpu.external = (traceWith e sig b k).cpu.external := (raised_fields _ _).2.2.2.2.1
  have dma : z.nic.cfg.dma = c6iMetalLayout.nicDma := (DmaRun.config hb sig k).1
  have rd : z.nic.dev.ctrl.readRequest = none := by rw [same,idle.history.read]
  have empty : z.nic.dev.ctrl.adminTail = none := by rw [same,idle.empty]
  have edge : Edge e sig k (traceWith e sig b k) (Direct.complete e z u).1
      (Direct.complete e z u).2 := step.retire
  obtain ⟨prefixOk,atY,atR⟩ := edge.actual rfl cov
  have data : ∀ event ∈ (obsWith e sig b k).mmioWrites, DmaRun.DataDoor event :=
    fun ev hit => .inl (events ev hit)
  rw [atY,atR] at reg
  rw [atR] at events
  have safe := cpu.preservesTx reg events
  have writes := active.stepTargets edge safe step
  have receiver := (active.edge edge safe).1
  have wire := a.cpu step cpu
  have phase : OnTx stage.nic p (Tx.emittedCount (obsWith e sig b) k) := ready
  obtain ⟨post,sent⟩ := phase.retire (e := e) (a := z) (t := u) dma wire
    (DmaRun.prepare_inputs dma writes.prepare).2
  have before : CqRing z.nic.dev z.cpu.external := by rw [same,ram]; exact ring
  have frame : Frame CqBytes z.cpu.external u.external.ram := by
    rw [ram]
    exact (cpu.bus step).mono fun _ hp => cq_dma hp
  obtain ⟨service,after,mono⟩ := phase.service step dma writes events rd empty wire before frame
  have kept := wire.after step (DmaRun.service_inputs dma writes (e.rxFrames z.stepNum)).2
  refine ⟨⟨rfl,prefixOk,(idle.step hb step priv data).1,a.advance kept,
    Nat.lt_succ_of_le a.time,?_,posted,?_,h,?_⟩,?_,?_,service⟩
  · rw [atY]; exact after
  · rw [emitted_succ,atR,atY]; exact post
  · rw [atY]; exact receiver
  · rw [atR]; exact sent
  · rw [atY,← same]; exact mono

theorem InFlight.done (h : InFlight w e sig b j p f k x)
    (count : x.nic.dev.ctrl.txCompleted = p+1) :
    IdleRank e sig b (p+1) k x := by
  obtain ⟨n,slot⟩ := h.phase.finished count
  exact ⟨h.actual,h.cover,h.idle,slot,h.ring,h.posted,n⟩

theorem InFlight.poll (h : InFlight w e sig b j p f k x)
    (hit : memLoad x.cpu.external (cqPtr p + 3) 8 &&& 1 ≠ BitVec.ofNat 8 (p / 256 % 2)) :
    IdleRank e sig b (p+1) k x :=
  h.done ((h.ring.poll h.phase.bounds.1 h.phase.bounds.2).mp hit)

theorem InFlight.edge (h : InFlight w e sig b j p f k x) (hb : Booted pin w e b)
    (edge : Edge e sig k x y r) (priv : x.cpu.CPL = 0)
    (empty : r.mmioWrites = []) (cpu : RunService.CpuDma e sig k x)
    (reg : RegisterStep e sig k x y r) :
    InFlight w e sig b j p f (k+1) y ∧
      x.nic.dev.ctrl.txCompleted ≤ y.nic.dev.ctrl.txCompleted ∧
      (∀ covered, Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w
        (traceWith e sig b) (obsWith e sig b) k covered) ∧
      RunIngress.ServiceAt e (steppedWith e sig b k) := by
  have actual := h.actual
  subst x
  obtain ⟨_,atY,obs⟩ := edge.actual rfl h.cover
  obtain ⟨t,step,_⟩ := retired_iff.mp edge
  have data : ∀ ev ∈ (obsWith e sig b k).mmioWrites, ev.offset = Reg.txSqDb := by
    rw [obs,empty]
    intro _ hit
    contradiction
  have noTx : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
    rw [obs]
    exact (Passive.empty empty).noTx
  have posted : Tx.publishedCount (obsWith e sig b) (k+1) = p+1 := by
    rw [published_succ,noTx,h.posted]
    rfl
  let z := steppedWith e sig b k
  have same : z.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have ev : Passive (barEvents z.nic.cfg t.external.ram) := by
    rw [same,← DmaRun.events_at (b := b) (sig := sig) (k := k) step,obs]
    exact Passive.empty empty
  have prev : OnTx z.nic.dev p (Tx.emittedCount (obsWith e sig b) k) := by
    rw [same]; exact h.phase
  have eq := prepared_passive (d := z.nic.dev) (e.nicInput z.stepNum) ev
    (by rw [same,h.idle.history.read]) (by rw [same,h.idle.empty])
  obtain ⟨_,active⟩ := h.receiver
  have checked : RegisterStep e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k) := by rw [atY,obs]; exact reg
  obtain ⟨post,sent,mono,service⟩ := h.origin.tick hb h.cover h.idle h.ring priv step cpu
    active checked data posted (prev.view eq)
  rw [← atY]
  exact ⟨post,mono,(fun _ => h.origin.kernel sent noTx priv),service⟩

end Kernel.Proofs.Direct.EgressRun
