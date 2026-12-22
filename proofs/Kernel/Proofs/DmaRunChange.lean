import Kernel.Proofs.DmaRunPrepare
import Kernel.Proofs.DmaRunHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {m : Ram} {s : TraceStates} {o : TraceEvents}

theorem AdminOrigin.keep (origin : AdminOrigin (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (change : DmaChange w e sig b k (steppedWith e sig b k) m) :
    let a := steppedWith e sig b k
    KeepsAdmin a.nic.cfg a.nic.dev a.cpu.external m := by
  let a := steppedWith e sig b k
  have same : a.nic = (traceWith e sig b k).nic := (raised_fields (sig k) (traceWith e sig b k)).1
  dsimp only
  intro tail live
  change a.nic.dev.ctrl.adminTail = some tail at live
  rw [same] at live
  obtain ⟨cmd,owed⟩ := origin tail live
  have head : a.nic.dev.adminHead = cmd.index := by rw [same]; exact owed.2.2.1
  change (a.nic.dev.adminHead = 11 ∨ a.nic.dev.adminHead = 12) ∧
    SameEntry a.nic.cfg a.cpu.external m a.nic.dev.adminHead
  rw [head]
  exact ⟨by cases cmd <;> decide,(admin_change hb change owed).symm⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Waiting.pending {cfg : Ena.Config} {d : Ena.Device}
    (wait : Waiting cfg d m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (hw : UserReady cfg d m) : TeardownPending (beginStep cfg d m) := by
  intro tail live
  obtain ⟨cmd,head,next,owed⟩ := wait tail live
  have busy : d.ctrl.adminTail ≠ none := by
    change d.ctrl.adminTail = some tail at live
    simp [live]
  exact TeardownAt.ofOwed (beginStep cfg d m) dma (hw.admin busy) head next owed (hw.stopped busy)

theorem noninterference (hb : Booted pin w e b)
    (rearm : let a := steppedWith e sig b k
             Service.Shadow.Rearmed a.nic.cfg a.nic.dev a.cpu.external)
    (read : (steppedWith e sig b k).nic.dev.ctrl.readRequest = none)
    (muted : Muted (steppedWith e sig b k).nic.dev)
    (admin : AdminOrigin (traceWith e sig b) (obsWith e sig b) k)
    (hw : let a := steppedWith e sig b k
          UserReady a.nic.cfg a.nic.dev a.cpu.external)
    (reads : let a := steppedWith e sig b k
             EgressRun.ReadsTx a.nic.cfg a.nic.dev a.cpu.external)
    (debt : ∀ p id f,
      let a := steppedWith e sig b k
      a.nic.dev.checkedOwedTx a.nic.cfg a.cpu.external = .unfetched ⟨p,id⟩ f →
      ∃ j, Kernel.Proofs.Checked.Tx.owed KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) j k p ∧
        Tx.publication KernelLinkMap.pinned pin w
          (traceWith e sig b) (obsWith e sig b) j p id f)
    (change : DmaChange w e sig b k (steppedWith e sig b k) m) :
    DmaDevice w e (steppedWith e sig b k) m := by
  let a := steppedWith e sig b k
  let i := e.nicInput a.stepNum
  have dma := (config hb sig k).1
  have bar : Frame a.nic.cfg.bar0Range.contains a.cpu.external m := by
    intro p hp
    apply change.outside
    intro hd
    have hi : p.toNat < 0x1a00000 := hd.2
    have lo : 0xa8000000 ≤ p.toNat := Nat.le_trans a.nic.cfg.inPciHole.1 hp.1
    omega
  have wait : Waiting a.nic.cfg a.nic.dev a.cpu.external := admin.waiting
  have ready := prepared i dma rearm read muted wait hw
  have targets := user_targets i dma rearm.events read muted wait hw
  have clean := (prepare_inputs dma targets.prepare).1
  rw [rearm.events] at clean
  have io := mirror_service i dma rearm.events read bar (admin.keep hb change)
    (wait.pending dma hw) reads ready.held (keep_change change debt) clean
  intro n agree
  rw [← locality_at hb sig k m n agree]
  exact mirror_outputs e io

end Kernel.Proofs.Direct.DmaRun
