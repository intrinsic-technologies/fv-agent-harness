import Kernel.Proofs.DmaRunControl
import Kernel.Proofs.DmaRunFetch
import Kernel.Proofs.DmaRunAsyncFrame

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m} {d x y z : Ena.Device}
  {i : Ena.Input} {ws vs : List DmaWrite} {fs : List ByteArray}

def Discharged (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (z : Ena.Device)
    (fs : List ByteArray) (ws : List DmaWrite) : Prop :=
  let p := d.ctrl.txCompleted
  Dma.txCompletionWrites ws = [] ∨ ∃ id fenced,
    z.ctrl.txCompleted = p + 1 ∧ z.ctrl.txPending = [] ∧
    (Dma.txCompletionWrites ws).map (fun x => x.addr.toNat) = Dma.txCompletionAddresses p ∧
    (∀ x ∈ Dma.txCompletionWrites ws, x.cause = .txCq id p fenced) ∧
    ((d.ctrl.txPending = [id] ∧ d.checkedOwedTx cfg m = .fetched ⟨p,id⟩) ∨
     ∃ f, d.checkedOwedTx cfg m = .unfetched ⟨p,id⟩ f ∧ fs = [f])

theorem Discharged.rx (r : Discharged cfg d m x fs ws) (h : RxFrame x y) (log : SameLogs ws vs) :
    Discharged cfg d m y fs vs := by
  have done : y.ctrl.txCompleted = x.ctrl.txCompleted := congrArg (fun d => d.ctrl.txCompleted) h.same
  have pending : y.ctrl.txPending = x.ctrl.txPending := congrArg (fun d => d.ctrl.txPending) h.same
  dsimp only [Discharged]
  rw [done,pending,log.tx]
  exact r

theorem Prepared.finish (p : Prepared d i s) (f : ReadyTx d s t) (c : Completion t u) :
    Control cfg d m i u.nic u.journal ∧
      Discharged cfg d m u.nic u.txFrames.reverse u.journal := by
  have no : Dma.txCompletionWrites t.journal = [] := by rw [f.log,p.noTx]
  have head := congrArg Ena.Device.adminHead f.keep
  have tail := congrArg (fun a => a.ctrl.adminTail) f.keep
  have ev : EventHeld s.nic t.nic :=
    ⟨congrArg (fun a => a.ctrl.groups) f.keep,congrArg (fun a => a.ctrl.disabled) f.keep,
     congrArg (fun a => a.ctrl.pendingEvents) f.keep,congrArg (fun a => a.ctrl.produced) f.keep,
     congrArg (fun a => a.ctrl.credits) f.keep,congrArg (fun a => a.ctrl.link) f.keep⟩
  have control : Control cfg d m i t.nic t.journal :=
    p.control.frame head tail ev (congrArg Dma.otherWrites f.log) (congrArg Dma.aenqWrites f.log)
  rcases c with rfl | ⟨id,rest,hp,after,tx,burst⟩
  · exact ⟨control,.inl no⟩
  obtain ⟨rfl,fromTx⟩ := f.source id rest hp
  obtain ⟨addr,cause,events,other⟩ := burst.tx no
  rw [after,tx]
  have eq : t.nic.ctrl.txCompleted = d.ctrl.txCompleted := f.count
  rw [eq] at addr cause
  refine ⟨control.frame rfl rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ other events,
    .inr ⟨id,t.nic.txFenced,congrArg Nat.succ eq,rfl,addr,cause,?_⟩⟩
  rcases fromTx with old | ⟨g,owe,frames⟩
  · exact .inl old
  · exact .inr ⟨g,owe,by rw [frames,p.tx]; rfl⟩

theorem service_result (e : PlatformEnv) {a : PlatformState}
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (rearm : Service.Shadow.Rearmed a.nic.cfg a.nic.dev a.cpu.external)
    (read : a.nic.dev.ctrl.readRequest = none) (muted : Muted a.nic.dev)
    (wait : Waiting a.nic.cfg a.nic.dev a.cpu.external)
    (hw : UserReady a.nic.cfg a.nic.dev a.cpu.external)
    (reads : EgressRun.ReadsTx a.nic.cfg a.nic.dev a.cpu.external) :
    let z := service e a a.cpu.external
    Control a.nic.cfg a.nic.dev a.cpu.external (e.nicInput a.stepNum) z.nic.dev (Kernel.Proofs.Checked.Platform.scheduledWrites e a) ∧
    Discharged a.nic.cfg a.nic.dev a.cpu.external z.nic.dev z.tx (Kernel.Proofs.Checked.Platform.scheduledWrites e a) := by
  let i := e.nicInput a.stepNum
  let s := prepareService a.nic.cfg a.nic.dev a.cpu.external i []
  let io := applyBar0Writes a.nic.cfg a.nic.dev a.cpu.external i
  have p : Prepared a.nic.dev i s := prepared i dma rearm read muted wait hw
  have targets := user_targets i dma rearm.events read muted wait hw
  have clean := (prepare_inputs dma targets.prepare).1
  have geometry := targets.tx
  rw [rearm.events] at clean geometry
  have pair : Same s s := ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ready,c⟩ := paired_tx pair i dma reads p.held (keeps_self reads.sources) clean geometry
  have front : Control a.nic.cfg a.nic.dev a.cpu.external i io.nic io.journal ∧
      Discharged a.nic.cfg a.nic.dev a.cpu.external io.nic io.txFrames io.journal := by
    unfold io applyBar0Writes
    rw [rearm.events]
    exact p.finish ready c
  have rx := async_frame a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i
  have logs := async_logs a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i io.journal
  exact ⟨front.1.rx rx logs,front.2.rx rx logs⟩

end Kernel.Proofs.Direct.DmaRun
