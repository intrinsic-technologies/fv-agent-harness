import Kernel.Proofs.ReplaySpec
import Kernel.Proofs.Lockstep
import Kernel.Proofs.World
import Kernel.Proofs.ServiceSimulation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w v : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {a b c x y : PlatformState} {o : StepObs} {k n : Nat}

structure PrivateStep (w : InitialWorld) (e : PlatformEnv) (a c : PlatformState)
    (o : StepObs) : Prop where
  paired : ∀ y, StatesAgreeOutside (w.inPayload 3) a y →
    ∃ z, Kernel.Proofs.Checked.Platform.step e y = .next z o ∧ StatesAgreeOutside (w.inPayload 3) c z ∧
      storesAt e a = storesAt e y ∧ Frame (w.inPayload 3) y.cpu.external z.cpu.external

theorem ProofAt.privateStep (h : ProofAt w e a) (step : Kernel.Proofs.Checked.Platform.step e a = .next c o) :
    PrivateStep w e a c o := by
  obtain ⟨t,ht,rfl,rfl⟩ := retired_iff.mp step
  constructor
  intro y same
  obtain ⟨u,hu,eq,store,keep⟩ := h.replay (outside_payload h.boundary.world 3) same ht
  have cold := h.boundary.cold
  obtain ⟨out,res⟩ := Service.paired_key h.boundary.world e same cold.dma cold.bar
    eq.cpu eq.uart eq.ram
  have cfg := congrArg NicState.cfg same.1
  refine ⟨_,?_,res,?_,?_⟩
  · rw [out]; exact hu.retire
  · rw [ht.stores,hu.stores,store]
  · have cpu : Frame (w.inPayload 3) y.cpu.external u.external.ram := keep
    exact cpu.trans (device_frame_on hu.retire hu.ram
      (cfg ▸ cold.dma) (cfg ▸ cold.bar) (key_disjoint h.boundary.world))

def PrivatePrefix (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) :=
  ∀ k < n, PrivateStep w e (steppedWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)

omit [Kernel.Proofs.NetworkConfig] in
theorem PrivatePrefix.run (h : PrivatePrefix w e sig b n)
    (start : StatesAgreeOutside (w.inPayload 3) b c) :
    CoveredPrefix e sig c n ∧ ObsEqWith e sig b c n ∧
    (∀ k ≤ n, StatesAgreeOutside (w.inPayload 3) (traceWith e sig b k) (traceWith e sig c k)) ∧
    ∀ k < n, storesAt e (steppedWith e sig b k) = storesAt e (steppedWith e sig c k) := by
  induction n with
  | zero =>
    refine ⟨covered_zero,fun _ lt => (Nat.not_lt_zero _ lt).elim,?_,
      fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
    rintro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact start
  | succ k ih =>
    obtain ⟨cover,obs,state,stores⟩ := ih (fun j hj => h j (by omega))
    have both := pair_signal (state k (Nat.le_refl _)) (sig k)
    obtain ⟨d,step,pair,store,_⟩ := (h k (Nat.lt_succ_self _)).paired _ both
    obtain ⟨atD,out,_⟩ := next_trace (sig := sig) (k := k) (b₀ := c) step
    refine ⟨covered_succ_iff.mpr ⟨cover,fun gap => gap.not_retires ⟨_,_,step⟩⟩,?_,?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact obs j lt
      · exact out.symm
    · intro j hj
      rcases Nat.lt_or_eq_of_le hj with lt|rfl
      · exact state j (by omega)
      · rw [atD]; exact pair
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact stores j lt
      · exact store

end Kernel.Proofs.Direct
