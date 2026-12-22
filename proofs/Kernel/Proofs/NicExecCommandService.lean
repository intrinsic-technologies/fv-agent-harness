import Kernel.Proofs.NicExecCommandNotify
import Kernel.Proofs.NicExecPrePostControl
import Kernel.Proofs.FlowCertNoticeNotify
import Kernel.Proofs.NicBarControlStep
import Kernel.Proofs.RunServiceRxEmpty

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState} {o : StepObs} {h k : Nat}

theorem Tracking.phase (q : Tracking h s.nic s.ram) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : AdminRegs cfg s.ram)
    (lo : 2 ≤ h) (hi : h < 10) (credit : h = 4 → s.nic.ctrl.credits = 16)
    (bytes : AqBytes s.ram h (wire h (request h))) (zero : h = 9 → RssZero s.ram) :
    let u := NicBar.adminPhase s i
    Tracking h u.nic u.ram ∧ Notice h s u := by
  dsimp only
  rcases q.status with r | r
  · cases ready : i.adminReady
    · simp only [NicBar.adminPhase,r.tail,ready,Bool.false_eq_true,ite_false]
      exact ⟨q,.refl _ _⟩
    · simp only [NicBar.adminPhase,r.tail,ready,ite_true]
      let u := withCtrl s {s.nic.ctrl with adminTail := none}
      have a := q.inactive
      have free : Inactive u.nic := ⟨a.read,a.tail,a.pending,a.pool,a.receive⟩
      have shape : LayoutAt h u.nic := ⟨r.layout.ready,r.layout.live,r.layout.enabled,r.layout.tx,
        r.layout.rx,r.layout.groups,r.layout.rss,r.layout.host,r.layout.openAQ,
        r.layout.extra,r.layout.fresh,r.layout.configured,r.layout.latch,r.layout.intact⟩
      have n : Notice h u (adminNotify i u (h+1)) := by
        have head : u.nic.adminHead = h := r.head
        simpa only [head] using notice u i dma regs head (by omega : h < 11)
      exact ⟨notify u i dma regs lo hi r.head r.clean free rfl shape credit bytes zero,
        ⟨n.frame,n.log,n.tx,n.produced,n.link,n.credits,n.pending⟩⟩
  · simp only [NicBar.adminPhase,r.tail]
    exact ⟨q,.refl _ _⟩

theorem acqMem {p : Addr} (hp : Window enaAcqBase 2048 p) : adminMemory p := by
  right
  change Window 0x1602000 2048 p at hp
  unfold Window at *
  omega

theorem Tracking.suffix (q : Tracking h s.nic s.ram) (out : EventResult s t 0 false) :
    Tracking h t.nic t.ram := by
  have frame := q.frame (out.kept.mono fun _ hp => acqMem hp)
  rw [out.nic]
  exact frame.events _

theorem noTraffic (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) :
    let a := serviceControl ((barEvents cfg m).foldl handle (beginStep cfg d m)) i
    Inactive a.nic → (applyBar0Writes cfg d m i).nic = a.nic :=
  inactive_device cfg d m i

theorem serviceDevice (step : Kernel.Proofs.Checked.Platform.step e x = .next y o)
    (retired : retiredMemory e x = some m) :
    let a := serviceControl (o.mmioWrites.foldl handle (beginStep x.nic.cfg x.nic.dev m))
      (e.nicInput x.stepNum)
    Inactive a.nic → y.nic.dev = a.nic := by
  obtain ⟨cpu,bus,rfl,rfl⟩ := retired_iff.mp step
  have eq := Option.some.inj (retired.symm.trans bus.ram)
  subst m
  intro a idle
  let i := e.nicInput x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev cpu.external.ram i
  have same : io.nic = a.nic := noTraffic x.nic.cfg x.nic.dev cpu.external.ram i idle
  have pool : io.nic.ctrl.rxPool = [] := by rw [same,idle.pool]
  change (Kernel.Proofs.Checked.Ena.deliverAsyncRx x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum) i).nic = a.nic
  rw [rx_empty_async pool]
  exact same

theorem controlExact (edge : Edge e sig k x y o)
    (retired : retiredMemory e (raiseSignal (sig k) x) = some m)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step x.nic.cfg m)
    (handled : o.mmioWrites.foldl handle (beginStep x.nic.cfg x.nic.dev m) = s)
    (read : s.nic.ctrl.readRequest = none) :
    let i := e.nicInput (raiseSignal (sig k) x).stepNum
    let t := eventSuffix (NicBar.adminPhase s i) i
    Inactive t.nic → ControlTail t y o ∧ y.nic.dev = t.nic := by
  intro i t idle
  have raised := (raised_fields (sig k) x).1
  have ctrl := control_tail edge retired (by rw [raised]; exact dma)
  have eq := serviceDevice edge retired
  have rd : readPhase s i = s := by simp only [readPhase,read]
  rw [raised,handled,control_split,rd] at ctrl eq
  exact ⟨ctrl idle.tail idle.pending (.inr ⟨idle.pool,idle.receive⟩),eq idle⟩

end Kernel.Proofs.Direct.NicExec.Admin
