import Kernel.Proofs.DmaRunResult

namespace Kernel.Proofs.Direct.NetRun.DeferredTx
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {i : Ena.Input}
  {d : Ena.Device} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {v : Fin 16}

theorem notifyCount (s : Kernel.Proofs.Checked.Ena.Step cfg m) (tail : Nat) (base : Nat)
    (eq : s.txFrames.length + base = s.nic.ctrl.txPending.length) :
    let t := ioNotify s true tail
    t.txFrames.length + base = t.nic.ctrl.txPending.length := by
  let P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.txFrames.length + base = t.nic.ctrl.txPending.length
  have one (t : Kernel.Proofs.Checked.Ena.Step cfg m) (h : P t) : Upon P (txOne t) := by
    simp only [txOne]
    apply Upon.input
    intro q _
    apply Upon.input
    rintro ⟨id,f⟩ _
    apply Upon.some
    change (f :: t.txFrames).length + base = (t.nic.ctrl.txPending ++ [id]).length
    change t.txFrames.length + base = t.nic.ctrl.txPending.length at h
    rw [List.length_cons,List.length_append,List.length_singleton]
    omega
  change P (ioNotify s true tail)
  simp only [ioNotify,Id.run,pure,↓reduceIte]
  split
  · split
    · exact eq
    · split
      · exact Upon.loop (P := P) one eq _
      · exact eq
  · exact eq

theorem fetchCount (pre : DmaRun.Prepared d i s) :
    let t := DmaRun.fetch s i
    t.txFrames.length + d.ctrl.txPending.length = t.nic.ctrl.txPending.length := by
  have eq : s.txFrames.length + d.ctrl.txPending.length = s.nic.ctrl.txPending.length := by
    rw [pre.tx,pre.held.pending,List.length_nil,Nat.zero_add]
  simp only [DmaRun.fetch]
  split
  · exact eq
  · split
    · exact notifyCount _ _ _ eq
    · exact eq

def Origin (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (fs : List ByteArray) : Prop :=
  fs = [] ∨ ∃ p id f, d.checkedOwedTx cfg m = .unfetched ⟨p,id⟩ f ∧ fs = [f]

theorem atFetch (pre : DmaRun.Prepared d i s) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (reads : EgressRun.ReadsTx cfg d m)
    (clean : DmaRun.JournalAway DmaRun.InputByte s.journal)
    (geometry : DmaRun.TxGeometry s.nic) :
    Origin cfg d m (serviceTx s i).txFrames.reverse := by
  obtain ⟨_,src,done⟩ := DmaRun.paired_tx (s := s) (t := s) ⟨rfl,rfl,rfl⟩ i dma reads
    pre.held (DmaRun.keeps_self reads.sources) clean geometry
  have keep : (serviceTx s i).txFrames = (DmaRun.fetch s i).txFrames := by
    rcases done with eq | ⟨_,_,_,_,tx,_⟩
    · rw [eq]
    · exact tx
  rw [keep]
  have size := fetchCount pre
  dsimp only at size
  cases hit : (DmaRun.fetch s i).nic.ctrl.txPending with
  | nil =>
    rw [hit,List.length_nil] at size
    have none : (DmaRun.fetch s i).txFrames = [] := List.length_eq_zero_iff.mp (by omega)
    exact .inl (by rw [none]; rfl)
  | cons id rest =>
    obtain ⟨rfl,old | ⟨f,owe,tx⟩⟩ := src.source id rest hit
    · rw [hit,old.1] at size
      have none : (DmaRun.fetch s i).txFrames = [] := List.length_eq_zero_iff.mp (by omega)
      exact .inl (by rw [none]; rfl)
    · exact .inr ⟨_,id,f,owe,by rw [tx,pre.tx]; rfl⟩

theorem atService (e : PlatformEnv) (x : PlatformState)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (armed : Service.Shadow.Rearmed x.nic.cfg x.nic.dev x.cpu.external)
    (read : x.nic.dev.ctrl.readRequest = none) (muted : DmaRun.Muted x.nic.dev)
    (wait : DmaRun.Waiting x.nic.cfg x.nic.dev x.cpu.external)
    (hw : DmaRun.UserReady x.nic.cfg x.nic.dev x.cpu.external)
    (reads : EgressRun.ReadsTx x.nic.cfg x.nic.dev x.cpu.external) :
    Origin x.nic.cfg x.nic.dev x.cpu.external (RunSecurity.service e x x.cpu.external).tx := by
  let i := e.nicInput x.stepNum
  change Origin _ _ _ (applyBar0Writes x.nic.cfg x.nic.dev x.cpu.external i).txFrames
  unfold applyBar0Writes
  rw [armed.events]
  have targets := DmaRun.user_targets i dma armed.events read muted wait hw
  have clean := (DmaRun.prepare_inputs dma targets.prepare).1
  have geometry := targets.tx
  rw [armed.events] at clean geometry
  exact atFetch (DmaRun.prepared i dma armed read muted wait hw) dma reads clean geometry

end Kernel.Proofs.Direct.NetRun.DeferredTx
