import Kernel.Proofs.RunGuardAnswerLanding
import Kernel.Proofs.RunGuardAnswerOrphanReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Commons)
open Assembly.Slice (UserResources Costed CheckedTick)
open BootPair (VisitAt)
open ProcessRun (lm)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

noncomputable def countAlive (x : PlatformState) (slots : List (Fin 16)) : Nat :=
  slots.foldr (fun u n => if Transport.live lm x u then n+1 else n) 0

noncomputable def alive (x : PlatformState) := countAlive x (List.finRange 16)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z c d : PlatformState} {i v : Fin 16} {ret : Addr}
  {k cost t total l q : Nat} {poll : Resume.Post}

omit [Kernel.Proofs.NetworkConfig] in
theorem countAlive.drop (live : Transport.live lm x i)
    (smaller : ∀ u, Transport.live lm d u → u ≠ i ∧ Transport.live lm x u)
    (slots : List (Fin 16)) :
    countAlive d slots ≤ countAlive x slots ∧ (i ∈ slots → countAlive d slots < countAlive x slots) := by
  induction slots with
  | nil => exact ⟨Nat.le_refl _,fun h => False.elim (List.not_mem_nil h)⟩
  | cons u slots ih =>
    have step (a : PlatformState) : countAlive a (u :: slots) =
        if Transport.live lm a u then countAlive a slots + 1 else countAlive a slots := rfl
    rw [step,step,List.mem_cons]
    obtain ⟨le,lt⟩ := ih
    by_cases present : Transport.live lm d u
    · obtain ⟨ne,old⟩ := smaller u present
      rw [ite_eq_left present,ite_eq_left old]
      refine ⟨by omega,fun h => ?_⟩
      have := lt (h.resolve_left (Ne.symm ne))
      omega
    rw [ite_eq_right present]
    by_cases old : Transport.live lm x u
    · rw [ite_eq_left old]
      exact ⟨by omega,fun _ => by omega⟩
    rw [ite_eq_right old]
    refine ⟨le,fun h => lt (h.resolve_left ?_)⟩
    intro eq
    exact old (eq ▸ live)

structure Reclaimed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (ret : Addr) (k : Nat) (x : PlatformState)
    (cost t : Nat) (z : PlatformState) : Prop where
  pick : RejectedPick w e sig b i ret k x cost t z
  data : SlotModel.DataKept x z
  system : UserState.System z.cpu
  off : z.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0
  common : Commons w e sig b t z
  resources : UserResources w z

end Kernel.Proofs.Direct.RunGuardCold
