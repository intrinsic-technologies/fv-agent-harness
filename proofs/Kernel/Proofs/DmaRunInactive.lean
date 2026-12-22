import Kernel.Proofs.DmaRunTxStable
import Kernel.Proofs.DmaRunKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem inactive (i : Ena.Input) (f : Option ByteArray) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (read : d.ctrl.readRequest = none) (groups : d.ctrl.groups = 0)
    (empty : d.ctrl.adminTail = none)
    (events : ∀ x ∈ barEvents cfg m, DataDoor x) :
    let io := applyBar0Writes cfg d m i
    adminView (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic = adminView d := by
  let a := (barEvents cfg m).foldl handle (beginStep cfg d m)
  let ctl := serviceControl a i
  let rx := finishRx ctl i
  let pre := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  have same : kernelView a.nic = kernelView d := data_doors (beginStep cfg d m) _ events
  have rd := congrArg (fun v => v.ctrl.readRequest) same
  have aq := congrArg (fun v => v.ctrl.adminTail) same
  have g := congrArg (fun v => v.ctrl.groups) same
  have ctrl : adminView ctl.nic = adminView a.nic := by
    rcases quiet_control a i (rd.trans read) (aq.trans empty) (.inl (g.trans groups)) with
      idle | ⟨_,_,drain⟩
    · unfold ctl
      rw [idle]
    · unfold ctl
      rw [drain]
      rfl
  have prep : pre.nic = rx.nic := (repaired rx [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have front : adminView (serviceTx pre i).nic = adminView pre.nic := by
    have eq := congrArg adminView (tx_stable pre dma i)
    exact eq
  have received := congrArg adminView (finish_receive ctl i).dev.same
  have suffix := congrArg adminView (async_frame cfg io.nic io.ram f i).same
  have start := congrArg adminView same
  exact suffix.trans (front.trans ((congrArg adminView prep).trans
    (received.trans (ctrl.trans start))))

theorem History.idle (h : History (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) t)
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (head : 11 ≤ (traceWith e sig b k).nic.dev.adminHead)
    (events : ∀ x ∈ (obsWith e sig b k).mmioWrites, DataDoor x)
    (empty : (traceWith e sig b k).nic.dev.ctrl.adminTail = none) :
    History (traceWith e sig b) (obsWith e sig b) (k+1) ∧
    adminView (traceWith e sig b (k+1)).nic.dev = adminView (traceWith e sig b k).nic.dev := by
  let a := steppedWith e sig b k
  have cpu : Protect (traceWith e sig b k) t.external.ram := by
    intro tail live
    rw [empty] at live
    contradiction
  refine ⟨(h.kernel hb step priv head events cpu (fun busy => (busy empty).elim)).1,?_⟩
  have eq : a.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  rw [events_at step] at events
  rw [(next_trace (b₀ := b) (sig := sig) (k := k) step.retire).1,← eq]
  exact inactive (d := a.nic.dev) (m := t.external.ram) (e.nicInput a.stepNum) (e.rxFrames a.stepNum) (config hb sig k).1
    (by rw [eq,h.read]) (by rw [eq,h.groups]) (by rw [eq,empty]) (by rw [eq]; exact events)

end Kernel.Proofs.Direct.DmaRun
