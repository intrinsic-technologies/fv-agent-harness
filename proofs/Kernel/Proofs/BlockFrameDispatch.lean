import Kernel.Proofs.BlockFrameHistory
import Kernel.Proofs.BlockFrameSurvive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BlockFrame
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def PrivilegedTick : Check := fun _ x _ _ => x.cpu.CPL = 0

def KernelSpan (s : TraceStates) (k l : Nat) : Prop :=
  ∀ t, k ≤ t → t < l → (s t).cpu.CPL = 0

def Mutator (s : TraceStates) (i : Slot) (k : Nat) : Prop :=
  ∃ u, u < k ∧ Call pin s i u ∧ nr s u ∈ [4,5,23,27,28,29] ∧ Interior s u k

variable {s : TraceStates} {i p : Slot} {j k l : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {init b c : PlatformState} {P : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem KernelSpan.trans (pre : KernelSpan s j k) (post : KernelSpan s k l) :
    KernelSpan s j l := by
  intro t lo hi
  by_cases h : t < k
  · exact pre t lo h
  exact post t (by omega) hi

omit [Kernel.Proofs.NetworkConfig] in
theorem KernelSpan.inside (pre : KernelSpan s j k) : Interior s j k := by
  intro t lo hi
  rw [pre t (by omega) hi]
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem KernelSpan.span (start : traceWith e sig init k = b) (cov : CoveredPrefix e sig init k)
    (path : Span e sig P k b l c)
    (kernel : ∀ {t a d o}, P t a d o → a.cpu.CPL = 0) :
    KernelSpan (traceWith e sig init) k l :=
  fun t lo hi => kernel ((path.traced start cov).2.2 t lo hi)

theorem Mutator.issue (lt : j < l) (call : Call pin s i j)
    (num : nr s j ∈ [4,5,23,27,28,29]) (post : KernelSpan s (j+1) l) :
    Mutator s i l := by
  refine ⟨j,lt,call,num,?_⟩
  intro t lo hi
  rw [post t lo hi]
  decide

theorem Mutator.other (changeAt : Mutator s p l) (lt : j < l) (tracked : Guard s i j l) : i ≠ p := by
  rintro rfl
  obtain ⟨u,ul,call,num,inside⟩ := changeAt
  rcases Nat.lt_trichotomy j u with before | eq | after
  · exact tracked.away u before ul ⟨call.1,call.2.1⟩
  · subst u
    exact tracked.allowed call num
  exact inside j after lt tracked.start

theorem Mutator.extend (changeAt : Mutator s p k) (le : k ≤ l) (post : KernelSpan s k l) :
    Mutator s p l := by
  obtain ⟨u,uk,call,num,inside⟩ := changeAt
  refine ⟨u,by omega,call,num,?_⟩
  intro t lo hi
  by_cases h : t < k
  · exact inside t lo h
  rw [post t (by omega) hi]
  decide

end Kernel.Proofs.Direct.BlockFrame
