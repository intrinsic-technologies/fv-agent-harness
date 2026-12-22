import Kernel.Proofs.TrapLandingUser
import Kernel.Proofs.SysTransitionRequest
import Kernel.Proofs.UserRunIssue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.SysTransition (GuardBytes)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k : Nat} {b c : PlatformState} {t : BusCpu} {i : Fin 16} {x y : View} {v : Int}

theorem Context.after (r : UserRun.Retired w e sig k c i t) (atK : RunSecurity.At I w e sig b k c)
    (support : UserRun.Support w c)
    (h : UserRun.Trap i (complete e (raiseSignal (sig k) c) t).1) :
    Context w e (complete e (raiseSignal (sig k) c) t).1 := by
  let d := complete e (raiseSignal (sig k) c) t
  have prev := Context.ofAt atK support.present support.precise
  have post := r.support atK.boot.1 support h.memory
  have edge : Edge e sig k c d.1 d.2 := r.step.retire
  have cfg := edge.timing.2.2.1
  refine ⟨prev.world,prev.env,prev.code.frame ?_,post.present,post.precise,
    (congrArg (·.dma) cfg).trans prev.dma,(congrArg (·.mmioBase) cfg).trans prev.bar⟩
  apply (r.full_frame atK).mono
  intro p hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold imm inText inRO at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem guard_bounds {p : Addr} (h : GuardBytes p) :
    0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0 := by
  rcases h with h | ⟨j,h⟩ <;> unfold Window at h <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Arrived.guards (h : Arrived v x y) : Frame GuardBytes x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  refine ⟨hp.input,?_⟩
  have := guard_bounds hp
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.TrapLanding
