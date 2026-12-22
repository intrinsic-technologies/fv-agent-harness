import Kernel.Proofs.AssemblySliceEnd
import Kernel.Proofs.NicAdminMacRecorded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open Assembly.Slice (Request Program ReturnedAt callerPC)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i n k : Nat}

def Rest (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) : Prop :=
  ∃ i ≤ n, Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i ∧
    (¬ Program (traceWith e sig b i) ∨
      ∃ up m j entry sp l,
        Request w e sig b up i (traceWith e sig b i) m j ∧ l ≤ n ∧
        ReturnedAt w e sig b up j (callerPC (traceWith e sig b i)) entry sp l (traceWith e sig b l))

structure Remaining : Prop where
  step : ∀ {w e sig b n}, Booted pin w e b → CoveredPrefix e sig b (n+1) →
    Rest w e sig b n → MacLog.At w e sig b n → Record w e sig b n

theorem Rest.mono (rest : Rest w e sig b n) (le : n ≤ k) : Rest w e sig b k := by
  obtain ⟨i,lo,first,other | ⟨online,m,j,ep,stack,l,r,bound,ret⟩⟩ := rest
  · exact ⟨i,Nat.le_trans lo le,first,.inl other⟩
  · exact ⟨i,Nat.le_trans lo le,first,.inr ⟨online,m,j,ep,stack,l,r,Nat.le_trans bound le,ret⟩⟩

structure BootEvidence (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop where
  checks : ∀ {n}, MacLog.PreUser (traceWith e sig b) n → MacLog.Checks w e sig b n
  continuing : ∀ {i}, Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i → Continuing w e sig b i

theorem BootEvidence.history (boot : BootEvidence w e sig b) (hb : Booted pin w e b)
    (early : ∀ t < i, (traceWith e sig b t).cpu.CPL ≠ 3) : MacLog.At w e sig b i := by
  induction i with
  | zero => exact .init hb
  | succ k ih =>
    have checked := boot.checks (n := k) (fun t hi => early t (Nat.lt_succ_of_le hi))
    exact checked.advance hb.1 (ih fun t hi => early t (Nat.lt_succ_of_lt hi))

theorem BootEvidence.atTick (boot : BootEvidence w e sig b) (hb : Booted pin w e b)
    (n : Nat) : MacLog.Checks w e sig b n ∨
      ∃ i ≤ n, Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i := by
  rcases Assembly.Slice.bootToGetpid hb sig n with ⟨_,path⟩ | ⟨i,le,first,_⟩
  · refine .inl (boot.checks ?_)
    intro t lt cpl
    have tick := (path.traced (b₀ := b) rfl covered_zero).2.2 t (Nat.zero_le _) (Nat.lt_succ_of_le lt)
    have bad := tick.kernel.symm.trans cpl
    contradiction
  · exact .inr ⟨i,le,first⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
