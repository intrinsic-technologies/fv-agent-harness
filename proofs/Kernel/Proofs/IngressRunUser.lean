import Kernel.Proofs.IngressRunControl
import Kernel.Proofs.UserRunStage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {i : Fin 16} {t u : BusCpu}
  {I : Invariant} {J : Strengthening}

omit [Kernel.Proofs.NetworkConfig] in
theorem userFreeFrame (r : UserRun.Retired w e sig k x i t)
    (free : t.Event_Blocked.NMI_BLOCKED = false) :
    Frame Excluded x.cpu.external t.external.ram := by
  intro p hp
  rcases UserRun.excluded_cases hp with dma | nmi
  · exact r.writes.nic p (.inl dma)
  have slot : ¬ (c6iMetalLayout.slotRange i).contains p := fun hit => slot_public i hit hp
  rcases r.writes.control with ⟨_,f⟩ | ⟨_,_,f⟩
  · exact f p slot
  refine f p ⟨slot,?_,fun hit => Bool.noConfusion (free.symm.trans hit.1.2)⟩
  rw [InterruptFrame.inside] at nmi
  change ¬ ((0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000))
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem userBacked (r : UserRun.Retired w e sig k x i t)
    (pre : PrivateBacked x.cpu.external)
    (kind : t.Event_Blocked.NMI_BLOCKED = false ∨
      UserRun.NmiEntry i e (raiseSignal (sig k) x) t) :
    PrivateBacked t.external.ram := by
  rcases kind with free | delivery
  · exact pre.frame (userFreeFrame r free)
  apply delivery.private_backed
  rw [(raised_fields (sig k) x).2.2.2.2.1]
  exact pre

theorem Context.userStep (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (slot : UserState.OnSlot i x) (pre : PrivateBacked x.cpu.external)
    (attempt : UserRun.Attempt w e sig k x i)
    (kind : ∀ v, BusStep e (raiseSignal (sig k) x) v →
      v.Event_Blocked.NMI_BLOCKED = false ∨ UserRun.NmiEntry i e (raiseSignal (sig k) x) v) :
    (retiredMemory e (raiseSignal (sig k) x)).isSome =
      (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome ∧
      ∀ t u, BusStep e (raiseSignal (sig k) x) t →
        BusStep (withRx e rx) (raiseSignal (sig k) y) u →
        Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  refine ⟨attempt.stage_user h slot.user.cpl,?_⟩
  intro t u left right
  have r := attempt.retired left
  exact h.userEffects slot.user.cpl left right (r.stage_twin h slot.user.cpl right)
    (userBacked r pre (kind t left)) (UserRun.stage_ist h slot.user.cpl right (kind t left))

end Kernel.Proofs.Direct.RunIngress
