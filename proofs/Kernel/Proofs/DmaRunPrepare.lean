import Kernel.Proofs.DmaRunMirror
import Kernel.Proofs.RxPair
import Kernel.Proofs.DmaCold
import Kernel.Proofs.NicBarEventSplit

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}
  {d : Ena.Device} {a : PlatformState}

def KeepsAdmin (cfg : Ena.Config) (d : Ena.Device) (m n : Ram) : Prop :=
  ∀ tail, d.ctrl.adminTail = some tail →
    (d.adminHead = 11 ∨ d.adminHead = 12) ∧ SameEntry cfg m n d.adminHead

private theorem Same.events (h : Same s t) (i : Ena.Input)
    (bar : Frame cfg.bar0Range.contains m n) :
    Same (NicBar.eventSuffix s i) (NicBar.eventSuffix t i) := by
  have front : Same (NicBar.offerEvent s i) (NicBar.offerEvent t i) := by
    simp only [NicBar.offerEvent,h.nic]
    repeat' first | with_reducible exact h | with_reducible exact h.ctrl _ | split
  have fr := front.bar bar
  simp only [NicBar.eventSuffix,NicBar.sendEvent,front.nic,
    DmaCold.reg_frame fr Reg.aenqBase 8 (by decide),
    DmaCold.reg_frame fr Reg.aenqCaps 4 (by decide)]
  split
  · apply Same.branch
    · exact (((front.bytes _ _ _).bytes _ _ _).field _ _ _ _).ctrl _
    · exact front
  · exact front

theorem mirror_control (h : Same s t) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (read : t.nic.ctrl.readRequest = none)
    (bar : Frame cfg.bar0Range.contains m n)
    (admin : KeepsAdmin cfg t.nic s.ram t.ram) (pending : TeardownPending s) :
    Same (serviceControl s i) (serviceControl t i) := by
  have left : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,h.nic,read]
  have right : NicBar.readPhase t i = t := by simp only [NicBar.readPhase,read]
  rw [NicBar.control_split,NicBar.control_split,left,right]
  apply Same.events _ i bar
  simp only [NicBar.adminPhase,h.nic]
  split
  · rename_i tail live
    apply Same.branch
    · have old : s.nic.ctrl.adminTail = some tail := by rw [h.nic,live]
      let u := withCtrl s {s.nic.ctrl with adminTail := none}
      let v := withCtrl t {t.nic.ctrl with adminTail := none}
      have pair : Same u v := by unfold u v; rw [h.nic]; exact h.ctrl _
      have hit := mirror_admin pair i tail dma (h.bar bar) (pending tail old) (admin tail live).2
      unfold u v at hit
      rw [h.nic] at hit
      exact hit
    · exact h
  · exact h

theorem Same.pending (h : Same s t) (i : Ena.Input) :
    Same (finishRx s i) (finishRx t i) := by
  simp only [finishRx,h.nic]
  split
  · split
    · dsimp only [writeRxCq]
      apply Same.queue
      repeat' apply Same.field
      exact h.ctrl _
    · exact h
  · exact h

theorem Same.repair (h : Same s t) (bar : Frame cfg.bar0Range.contains m n)
    {off : Nat} (hi : off + 4 ≤ barSize) :
    Same (Service.Shadow.repair s off) (Service.Shadow.repair t off) := by
  have reg := (Service.Shadow.same_of_full (h.bar bar) hi).reg
  simp only [Service.Shadow.repair,regCurrent,readReg,reg,h.nic]
  apply Same.branch
  · exact h
  · exact h.field _ _ _ _

theorem mirror_prepare (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (read : d.ctrl.readRequest = none) (bar : Frame cfg.bar0Range.contains m n)
    (admin : KeepsAdmin cfg d m n) (pending : TeardownPending (beginStep cfg d m)) :
    Same (prepareService cfg d m i []) (prepareService cfg d n i []) := by
  have start : Same (beginStep cfg d m) (beginStep cfg d n) := ⟨rfl,rfl,rfl⟩
  have received := (mirror_control start i dma read bar admin pending).pending i
  have ver := received.repair bar (off := Reg.ver) (by decide)
  have ctrlVer := ver.repair bar (off := Reg.ctrlVer) (by decide)
  have caps := ctrlVer.repair bar (off := Reg.caps) (by decide)
  have sts := caps.repair bar (off := Reg.devSts) (by decide)
  exact sts.repair bar (off := Reg.acqTail) (by decide)

theorem mirror_service (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (idle : barEvents cfg m = []) (read : d.ctrl.readRequest = none)
    (bar : Frame cfg.bar0Range.contains m n) (admin : KeepsAdmin cfg d m n)
    (pending : TeardownPending (beginStep cfg d m))
    (reads : EgressRun.ReadsTx cfg d m)
    (held : TxHeld d (prepareService cfg d m i []).nic)
    (keep : KeepsTx cfg d m n)
    (clean : JournalAway InputByte (prepareService cfg d m i []).journal) :
    let l := applyBar0Writes cfg d m i
    let r := applyBar0Writes cfg d n i
    Same l r ∧ l.mmioWrites = r.mmioWrites := by
  have other := Service.Shadow.events_frame idle (bar.mono fun _ h => h.1)
  have pre := mirror_prepare i dma read bar admin pending
  have step := (paired_fetch pre i reads held keep clean).1.complete i.txReady
  dsimp only [applyBar0Writes]
  rw [idle,other]
  exact ⟨⟨step.nic,congrArg List.reverse step.tx,step.log⟩,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem mirror_outputs (e : PlatformEnv)
    (io : let i := e.nicInput a.stepNum
          let l := applyBar0Writes a.nic.cfg a.nic.dev a.cpu.external i
          let r := applyBar0Writes a.nic.cfg a.nic.dev n i
          Same l r ∧ l.mmioWrites = r.mmioWrites) :
    DmaOutputs (service e a a.cpu.external) (service e a n) := by
  let i := e.nicInput a.stepNum
  let l := applyBar0Writes a.nic.cfg a.nic.dev a.cpu.external i
  let r := applyBar0Writes a.nic.cfg a.nic.dev n i
  let f := e.rxFrames a.stepNum
  have matchRx := RxPair.async_coupled (cfg := a.nic.cfg) (d := l.nic) (f := r.nic)
    (m := l.ram) (n := r.ram) (a := f) (b := f) i (congrArg Ena.Device.nonHash io.1.nic) rfl
  refine ⟨io.2,io.1.tx,?_⟩
  apply congrArg (outsideWrites c6iMetalLayout.nicDma)
  change l.journal ++ (Kernel.Proofs.Checked.Ena.deliverAsyncRx a.nic.cfg l.nic l.ram f i).journal =
    r.journal ++ (Kernel.Proofs.Checked.Ena.deliverAsyncRx a.nic.cfg r.nic r.ram f i).journal
  rw [matchRx.journal.eq rfl]
  exact congrArg (· ++ _) io.1.journal

end Kernel.Proofs.Direct.DmaRun
