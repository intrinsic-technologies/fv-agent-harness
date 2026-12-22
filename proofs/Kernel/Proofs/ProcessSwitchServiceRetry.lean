import Kernel.Proofs.AssemblyParkLoop
import Kernel.Proofs.FsRunChannels

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (ParkHandler ParkPrefix)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000

def ServiceRetry (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (j : Nat) : Prop :=
  ∃ w u ret idle first n flag k x t a,
    ParkHandler w e sig b u ret idle first n flag k x t a ∧
    roundSlot first n = 0 ∧ (ParkPrefix first n x.cpu.external ∨
      procWord (roundSlot first n) x.cpu.external 14 = 30) ∧
    t ≤ j ∧ ∀ r, t ≤ r → r ≤ j → Transport.blockedRetry FsRun.lm pin (traceWith e sig b) r

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {first n k t j : Nat} {idle flag : Bool} {P : Check}

theorem ServiceRetry.ofSpan
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (zero : roundSlot first n = 0)
    (scan : ParkPrefix first n x.cpu.external ∨ procWord (roundSlot first n) x.cpu.external 14 = 30)
    (path : Span e sig P t a j c)
    (blocked : ∀ {q z}, Span e sig P t a q z →
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) q) : ServiceRetry e sig b j := by
  refine ⟨w,u,ret,idle,first,n,flag,k,x,t,a,h,zero,scan,?_⟩
  suffices Span e sig P t a j c ∧ t ≤ j ∧
      ∀ r, t ≤ r → r ≤ j → Transport.blockedRetry FsRun.lm pin (traceWith e sig b) r from
    this.2
  refine path.fold (fun q z => Span e sig P t a q z ∧ t ≤ q ∧
    ∀ r, t ≤ r → r ≤ q → Transport.blockedRetry FsRun.lm pin (traceWith e sig b) r)
    ⟨.zero _ _,Nat.le_refl _,?_⟩ ?_
  · intro r lo hi
    obtain rfl := Nat.le_antisymm hi lo
    exact blocked (.zero _ _)
  rintro q y z o ⟨pre,le,prev⟩ edge tick
  have more := pre.snoc edge tick
  refine ⟨more,Nat.le_succ_of_le le,?_⟩
  intro r lo hi
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · exact prev r lo (Nat.le_of_lt_succ lt)
  exact blocked more

theorem ServiceRetry.blocked (s : ServiceRetry e sig b j) :
    Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,le,all⟩ := s
  exact all j le (Nat.le_refl _)

end Kernel.Proofs.Direct.NetRun
