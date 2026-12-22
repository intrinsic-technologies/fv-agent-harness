import Kernel.Proofs.RegistryPCFirstCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model a : PlatformState} {i n : Nat}

theorem Scheduled.launchThrough (h : Scheduled w e sig model up i a)
    (p : Resume.PlanCost e sig (FirstStep w e sig) 243 i a
      (BootPair.FirstVisit (FirstLaunch w e sig model up i a))) (lo : i ≤ n) :
    let s := traceWith e sig model
    (∃ j ≤ n, i + 243 ≤ j ∧ Span e sig (FirstStep w e sig) i a j (s j) ∧
      BootPair.FirstVisit (FirstLaunch w e sig model up i a) j (s j)) ∨
    (CoveredPrefix e sig model (n+1) ∧ Span e sig (FirstStep w e sig) i a (n+1) (s (n+1)) ∧
      ∀ t, i ≤ t → t ≤ n → FirstStep w e sig t (s t) (s (t+1)) (obsWith e sig model t)) := by
  obtain ⟨j,_,hi,last,cov,path,steps⟩ :=
    p.history.toPrefix.traceBound h.state h.covered (Nat.le_succ_of_le lo)
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · obtain ⟨_,elapsed,post⟩ := last.resolve_left (Nat.ne_of_lt lt)
    exact .inl ⟨j,Nat.le_of_lt_succ lt,elapsed,path,post⟩
  · exact .inr ⟨cov,path,fun t left right => (steps t left (Nat.lt_succ_of_le right)).2⟩

theorem Scheduled.launchAt (h : Scheduled w e sig model up i a)
    (p : Resume.PlanCost e sig (FirstStep w e sig) 243 i a
      (BootPair.FirstVisit (FirstLaunch w e sig model up i a)))
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig model) n) :
    i + 243 ≤ n ∧ Span e sig (FirstStep w e sig) i a n (traceWith e sig model n) ∧
      BootPair.FirstVisit (FirstLaunch w e sig model up i a) n (traceWith e sig model n) := by
  have lo : i ≤ n := Nat.le_of_not_gt fun lt => h.prior n lt first.1
  rcases h.launchThrough p lo with ⟨j,hi,elapsed,path,slot,out⟩ | ⟨_,_,steps⟩
  · rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact (first.2 j lt slot.1).elim
    · exact ⟨elapsed,path,slot,out⟩
  · have priv := (FirstStep.tick (model := model) (steps n lo (Nat.le_refl n))).kernel
    have bad := priv.symm.trans first.1
    contradiction

theorem FirstLaunch.entry {c : PlatformState} (h : FirstLaunch w e sig model up i a n c) :
    Kernel.Proofs.Checked.FirstUser (traceWith e sig model) n ∧ c.cpu.RIP = bump (elfEntry w.elfService) ∧
    c.cpu.GPR[4] = 0x103feffc0 ∧ c.cpu.GPR[0] = 0 := by
  obtain ⟨_,_,_,_,_,out⟩ := h.traced
  exact ⟨out.first.first,out.first.pc,out.first.rsp,out.first.rax⟩

end Kernel.Proofs.Registry
