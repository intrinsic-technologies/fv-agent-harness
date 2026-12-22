import Kernel.Proofs.PrepPlanStages

namespace Kernel.Proofs.Direct.PrepPlan
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.Execution
open Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

universe u

def quietAfter (quiet : Bool) (signal : Option AsyncSignal) : Bool :=
  quiet && signal.isNone

abbrev Invariant (A : Type u) := Bool → A → GrubBoot.State → Prop
abbrev Rank (A : Type u) := A → GrubBoot.State → Nat

structure Progress (e : PlatformEnv) (h : Hardware) {A : Type u}
    (I : Invariant A) (rank : Rank A) : Prop where
  move : ∀ {quiet a s}, I quiet a s → terminal s = false → ∀ signal,
    ∃ b t, Move e h signal s t ∧ I (quietAfter quiet signal) b t ∧
      (quietAfter quiet signal = true → rank b t < rank a s)

variable {e : PlatformEnv} {h : Hardware} {sig : SignalSchedule}
variable {A : Type u} {I : Invariant A} {rank : Rank A}
variable {q : Bool} {a : A} {s : GrubBoot.State}

def Holds (I : Invariant A) (s : GrubBoot.State) : Prop := ∃ q a, I q a s

end Kernel.Proofs.Direct.PrepPlan
