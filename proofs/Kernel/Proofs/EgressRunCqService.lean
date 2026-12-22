import Kernel.Proofs.EgressRunCqPrepare
import Kernel.Proofs.EgressRunCqWrite
import Kernel.Proofs.DmaRunFetch
import Kernel.Proofs.EgressRunTransit
import Kernel.Proofs.EgressRunBoot

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {p : Nat} {f : ByteArray} {e : PlatformEnv} {a : PlatformState} {t : BusCpu}

def DriverRequest : TxOwed → Prop
  | .idle => True
  | .unfetched request _ | .fetched request => request.id = 0
  | .invalid => False

theorem DriverRequest.idle (tail : d.ctrl.txTail = none) (empty : d.ctrl.txPending = []) :
    DriverRequest (d.checkedOwedTx cfg m) := by
  simp [Device.checkedOwedTx,tail,empty,DriverRequest]

theorem DriverRequest.pending (tail : d.ctrl.txTail = none) (single : d.ctrl.txPending = [0]) :
    DriverRequest (d.checkedOwedTx cfg m) := by
  simp [Device.checkedOwedTx,tail,single,DriverRequest]

theorem DriverRequest.submitted (ready : ReadyToFetch d p)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (wire : WireAt m p f) :
    DriverRequest (d.checkedOwedTx cfg m) := by
  rw [ready.inspect dma wire]
  rfl

private theorem only_zero {u : Kernel.Proofs.Checked.Ena.Step cfg m} (source : DmaRun.ReadyTx s.nic s u)
    (req : DriverRequest (s.nic.checkedOwedTx cfg m)) :
    u.nic.ctrl.txPending = [] ∨ u.nic.ctrl.txPending = [0] := by
  cases pending : u.nic.ctrl.txPending with
  | nil => exact .inl rfl
  | cons id rest =>
    obtain ⟨rfl,old | fresh⟩ := source.source id rest pending
    · rw [old.2] at req
      exact .inr (congrArg (fun x => [x]) (show id = 0 from req))
    · obtain ⟨_,owe,_⟩ := fresh
      rw [owe] at req
      exact .inr (congrArg (fun x => [x]) (show id = 0 from req))

theorem CqRing.transmit (h : CqRing s.nic s.ram) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (req : DriverRequest (s.nic.checkedOwedTx cfg m))
    (sources : TxSources cfg s.nic m) (clean : DmaRun.JournalAway DmaRun.InputByte s.journal)
    (geometry : DmaRun.TxGeometry s.nic) :
    CqRing (serviceTx s i).nic (serviceTx s i).ram := by
  have valid : s.nic.checkedOwedTx cfg m ≠ .invalid := by
    intro eq
    rw [eq] at req
    exact req
  have source := (DmaRun.paired_fetch (s := s) (t := s) ⟨rfl,rfl,rfl⟩ i ⟨valid,sources⟩
    (.refl _) (DmaRun.keeps_self sources) clean).2
  let u := DmaRun.fetch s i
  have ram : u.ram = s.ram := by
    rw [← u.replayed,← s.replayed]
    exact congrArg (replayWrites m) source.log
  have cur : CqRing u.nic u.ram := ram.symm ▸ h.same source.count
  change CqRing (completeTx u i.txReady).nic (completeTx u i.txReady).ram
  rcases only_zero source req with empty | pending
  · have eq : completeTx u i.txReady = u := by simp only [completeTx,show u.nic.ctrl.txPending = [] from empty]
    rw [eq]
    exact cur
  · exact cur.complete dma pending _ (geometry.fetch i).target

theorem CqRing.retire (h : CqRing a.nic.dev a.cpu.external)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (cpu : Frame CqBytes a.cpu.external t.external.ram)
    (targets : DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum))
    (count : let pre := prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)
             pre.nic.ctrl.txCompleted = a.nic.dev.ctrl.txCompleted)
    (req : let pre := prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)
           DriverRequest (pre.nic.checkedOwedTx a.nic.cfg t.external.ram))
    (sources : let pre := prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)
               TxSources a.nic.cfg pre.nic t.external.ram) :
    let y := (Direct.complete e a t).1
    CqRing y.nic.dev y.cpu.external := by
  let i := e.nicInput a.stepNum
  have start := (h.frame cpu).prepare i dma targets.prepare count
  have done := start.transmit i dma req sources (DmaRun.prepare_inputs dma targets.prepare).1
    targets.tx
  exact done.async (e.rxFrames a.stepNum) i dma targets.asyncRx

theorem CqRing.before (h : CqRing a.nic.dev a.cpu.external)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (cpu : Frame CqBytes a.cpu.external t.external.ram)
    (idle : Unposted a.nic.dev)
    (quiet : Tx.txDoorbellWrites (Direct.complete e a t).2 = [])
    (targets : DmaRun.PrepareTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum))
    (rx : RxPost.Targets a.nic.cfg
      (applyBar0Writes a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).nic) :
    let y := (Direct.complete e a t).1
    CqRing y.nic.dev y.cpu.external := by
  let i := e.nicInput a.stepNum
  let stage := prepared a.nic.cfg a.nic.dev t.external.ram i
  have skip (x : MmioWriteEvent) (hx : x ∈ barEvents a.nic.cfg t.external.ram) :
      x.offset ≠ Reg.txSqDb := by
    intro eq
    have hit : x ∈ Tx.txDoorbellWrites (Direct.complete e a t).2 :=
      List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr eq⟩
    rw [quiet] at hit
    contradiction
  have pre : Unposted stage.nic := (idle.prepare i skip).1
  have ring : CqRing stage.nic stage.ram :=
    (h.frame cpu).prepare i dma targets (pre.2.2.1.trans idle.2.2.1.symm)
  have done : CqRing (serviceTx stage i).nic (serviceTx stage i).ram := by
    rw [idle_service (s := stage) i pre.1 pre.2.1]
    exact ring
  exact done.async (e.rxFrames a.stepNum) i dma rx

end Kernel.Proofs.Direct.EgressRun
