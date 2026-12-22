import Kernel.Proofs.ProcessRingsLogged
import Kernel.Proofs.FsSyscallNoAllocUsed

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRings (HeadSite live_mono)
open Kernel.Proofs.Registry.PC.Avoid (Logged)
open FsRecovery.Close (UsedAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {o : StepObs} {k l n t : Nat} {P : Addr → Prop}
  {p : ProcessView.Rings.Pipe}

theorem used_of_live {s : TraceStates} (live : ProcessView.Rings.live s k p (n+1))
    (lo : k < l) (hi : l ≤ k+n+1) : UsedAt (s l).cpu.external p := by
  have h := (live_mono (m := l-k-1+1) (by omega) live).2
  rw [show k + (l-k-1+1) = l by omega] at h
  unfold ProcessView.Rings.allocated ProcessView.Rings.base at h
  rw [Nat.mul_comm p.val] at h
  exact eq_of_beq h

variable [Kernel.Proofs.NetworkConfig]

theorem RowsAt.ofUsedRows
    (rows : ∀ p, UsedAt (traceWith e sig b t).cpu.external p →
      Frame (BootRow p) (traceWith e sig b t).cpu.external (traceWith e sig b (t+1)).cpu.external ∧
      ¬ HeadSite (traceWith e sig b) t p) : RowsAt e sig b t := by
  rintro k n rfl user kernel p live
  have pos : k < k+n := by
    apply Nat.lt_of_not_ge
    intro h
    exact kernel (by rw [show k+n = k by omega]; exact user)
  obtain ⟨fr,no⟩ := rows p (used_of_live live pos (by omega))
  exact .inl ⟨quiet_of_row fr,no⟩

theorem RowsAt.ofRelease
    (step : KernelChecked w e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) o)
    (rows : ∀ p, UsedAt (traceWith e sig b t).cpu.external p →
      Frame (BootRow p) (traceWith e sig b t).cpu.external (traceWith e sig b (t+1)).cpu.external ∧
      (KernelInterruption w e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) o ∨
        StoresAvoid (BootRow p) e sig t (traceWith e sig b t))) : RowsAt e sig b t := by
  apply RowsAt.ofUsedRows
  intro p used
  obtain ⟨fr,src⟩ := rows p used
  exact ⟨fr,fun ⟨_,pc,ptr,next⟩ => kernel_noHead step src pc ptr next⟩

theorem RowsAt.ofPipe2
    (log : Logged P w e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) o)
    (le : l ≤ t)
    (kernel : ∀ u, l ≤ u → u < t → (traceWith e sig b u).cpu.CPL ≠ 3)
    (keep : ∀ p, UsedAt (traceWith e sig b l).cpu.external p → ∀ q, BootRow p q → P q) :
    RowsAt e sig b t := by
  apply RowsAt.ofLoggedLive log
  intro k n eq user p live
  have lt : k < t := by
    apply Nat.lt_of_not_ge
    intro h
    rw [show k = t by omega,log.kernel.priv.1] at user
    exact absurd user (by decide)
  have before : k < l := Nat.lt_of_not_ge fun h => kernel k h lt user
  exact keep p (used_of_live live before (by omega))

end Kernel.Proofs.Direct.SlotModel.SysTransition
