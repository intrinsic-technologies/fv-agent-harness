import Kernel.Proofs.BootPairContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix Joins)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State} {original : Ram}
  {x y model : PlatformState} {u v : BusCpu} {dev : BootNic} {sig : SignalSchedule} {k : Nat}

variable {start : PlatformState} {J : Relation}

structure Pairing (w : InitialWorld) (s : GrubBoot.State) (source tail : PlatformEnv)
    (start model : PlatformState) (sig : SignalSchedule) (J : Relation) : Prop where
  suffix : Suffix source tail s
  boot : Booted pin w tail model
  initial : Rel w s start.cpu.external start model
  rule : Local w s source tail start model sig J

theorem Pairing.atBoundary (h : Pairing w s source tail start model sig J)
    (cov : CoveredPrefix source sig start k) :
    Context w s source tail start model sig J k
      (traceWith source sig start k) (traceWith tail sig model k) := by
  induction k with
  | zero => exact .init h.suffix h.boot h.initial h.rule.init
  | succ k ih => exact (h.rule.advance (ih (cov.mono (Nat.le_succ k))) cov).1

theorem Pairing.matched (h : Pairing w s source tail start model sig J)
    (cov : CoveredPrefix source sig start k) : MatchedBoundary source start tail model sig k :=
  h.rule.matched (h.atBoundary cov)

theorem Pairing.effects (h : Pairing w s source tail start model sig J)
    (cov : CoveredPrefix source sig start (k+1)) : Effects w source tail start model sig k :=
  (h.rule.advance (h.atBoundary (cov.mono (Nat.le_succ k))) cov).2

theorem Pairing.run (h : Pairing w s source tail start model sig J)
    (cov : CoveredPrefix source sig start k) :
    MatchedBoundary source start tail model sig k ∧
    Rel w s start.cpu.external (traceWith source sig start k) (traceWith tail sig model k) ∧
    (CoveredPrefix source sig start (k+1) → Effects w source tail start model sig k) :=
  ⟨h.matched cov,(h.atBoundary cov).rel,h.effects⟩

def Rules (w : InitialWorld) (s : GrubBoot.State) (source tail : PlatformEnv)
    (start model : PlatformState) : Prop :=
  ∀ signals, ∃ J : Relation, Local w s source tail start model (shiftSchedule s.index signals) J

end Kernel.Proofs.Direct.BootPair
