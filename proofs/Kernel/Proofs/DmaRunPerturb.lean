import Kernel.Proofs.DmaRunChange
import Kernel.Proofs.DmaRunWaitingSafe
import Kernel.Proofs.DmaRunGuards

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cfg : Ena.Config} {d : Ena.Device} {m n : Ram}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}

theorem Waiting.perturbed (wait : Waiting cfg d m) (keep : KeepsAdmin cfg d m n) :
    Waiting cfg d n := by
  intro tail live
  obtain ⟨cmd,head,door,owed⟩ := wait tail live
  have same := (keep tail live).2
  rw [head] at same
  dsimp only [SameEntry,ringEntry] at same
  rw [Nat.mod_eq_of_lt (show cmd.index < 32 by cases cmd <;> decide)] at same
  refine ⟨cmd,head,door,?_⟩
  cases cmd <;> simp only [DestroyCommand.index] at same head <;>
    simpa only [Device.owedDestroy,head,DestroyCommand.index,bind,Option.bind,same] using owed

theorem KeepsTx.readsTx (keep : KeepsTx cfg d m n) (reads : EgressRun.ReadsTx cfg d m) :
    EgressRun.ReadsTx cfg d n := by
  have eq : d.checkedOwedTx cfg n = d.checkedOwedTx cfg m := by
    cases live : d.ctrl.txTail with
    | none => simp only [Device.checkedOwedTx,live]
    | some tail =>
      rcases debt_at_tail reads.valid live with ⟨_,q,hq,zero⟩ | ⟨q,id,f,u⟩
      · simp [Device.checkedOwedTx,live,hq,zero]
      obtain ⟨wire,hi,sz⟩ := reads.sources _ _ _ u.owed
      have hit : readTx cfg d n q = some (id,f) :=
        read_tx u.read u.queue wire hi sz (keep _ _ _ u.owed).2.2
      simp only [Device.checkedOwedTx,live,u.queue,u.count,hit,u.read]
  refine ⟨by rw [eq]; exact reads.valid,?_⟩
  intro p id f owed
  rw [eq] at owed
  obtain ⟨wire,hi,sz⟩ := reads.sources _ _ _ owed
  exact ⟨wire.frame rfl ((keep _ _ _ owed).2.2.mono fun _ hp => .inl hp),hi,sz⟩

variable [Kernel.Proofs.NetworkConfig]

theorem perturbed_guards (hb : Booted pin w e b)
    (arm : let a := steppedWith e sig b k
           Service.Shadow.Rearmed a.nic.cfg a.nic.dev a.cpu.external)
    (history : UserHistory (traceWith e sig b) (obsWith e sig b) k)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k (traceWith e sig b k))
    (hw : let x := traceWith e sig b k
          UserReady x.nic.cfg x.nic.dev x.cpu.external)
    (change : DmaChange w e sig b k (steppedWith e sig b k) m) :
    let a := steppedWith e sig b k
    Guards a.nic.cfg a.nic.dev m (e.nicInput a.stepNum) := by
  let a := steppedWith e sig b k
  have dma := (config hb sig k).1
  have bar : Frame a.nic.cfg.bar0Range.contains a.cpu.external m := by
    intro p hp
    apply change.outside
    intro hd
    have hi : p.toNat < 0x1a00000 := hd.2
    have lo : 0xa8000000 ≤ p.toNat := Nat.le_trans a.nic.cfg.inPciHole.1 hp.1
    omega
  have nic : a.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have ram : a.cpu.external = (traceWith e sig b k).cpu.external :=
    (raised_fields _ _).2.2.2.2.1
  have ready : UserReady a.nic.cfg a.nic.dev a.cpu.external := by rw [nic,ram]; exact hw
  have rearm := rearmed_bar arm bar
  have origin := history.admin.origin
  have wait := origin.waiting.perturbed (origin.keep hb change)
  have valid := debt.raised (sig k)
  have keep := keep_change change (fun _ _ _ h => valid.unfetched h)
  obtain ⟨writes,inputs⟩ := user_inputs (e.nicInput a.stepNum) dma rearm
    (by rw [nic]; exact history.read) (by rw [nic]; exact history.muted) wait
    (ready.frame (bar.mono fun _ hp => hp.bar _)) (keep.readsTx valid.readsTx)
  exact Guards.ofService writes inputs (AdminGuard.quiet rearm.events (wait.safe dma))

end Kernel.Proofs.Direct.DmaRun
