import Kernel.Proofs.EgressRunMac

namespace Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a : PlatformState}
  {k l : Nat}

theorem events_mono {α : Type} {f : Nat → List α} {v : α} (le : k ≤ l)
    (h : v ∈ prefixEvents f k) : v ∈ prefixEvents f l := by
  unfold prefixEvents at h ⊢
  rw [List.mem_flatMap] at h ⊢
  obtain ⟨j,lt,hj⟩ := h
  exact ⟨j,List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp lt) le),hj⟩

variable [Kernel.Proofs.NetworkConfig]

theorem later {log : MacLog.Stores} (done : MacLog.Complete w log k) (le : k ≤ l)
    (h : MacLog.History w log l a) : MacLog.Complete w log l :=
  fun i => (h.seen_iff (i := i)).mpr ⟨_,events_mono le (done i).mem⟩

theorem bellComplete {k0 : Nat} (adopted : EgressRun.Adopted w e sig b k) (le : k ≤ k0) :
    ∀ l, k0 ≤ l → (traceWith e sig b l).cpu.RIP = 0x209e14 → MacLog.At w e sig b l →
      MacLog.Complete w (MacLog.stores e sig b) l :=
  fun _ hl _ hist => later adopted.complete (Nat.le_trans le hl) hist

end Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Mac
