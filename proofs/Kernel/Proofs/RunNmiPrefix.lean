import Kernel.Proofs.RunNmiDispatchAfter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {start b c : PlatformState} {k j n : Nat} {i : Fin 16} {I : Invariant}

theorem pauseThrough (cur : Resume.Boundary (RunPrefix I) w e sig start k b)
    (old : UserRun.AtUser w sig k i b) (lo : k ≤ n) :
    ∃ m c, k+2*m ≤ n ∧ UserPauses i w e sig k b (k+2*m) c ∧
      (Resumed i w e sig start (k+2*m) c ∨
        ∃ d z o r, UserRoundTrip i w e sig (k+2*m) c d z o r ∧
          (n = k+2*m ∨ n = k+2*m+1)) := by
  have src : Resume.Boundary (RunPrefix (AtSlot i)) w e sig start k b :=
    ⟨cur.boot,cur.covered,cur.atIndex,⟨cur.inv.1,old⟩,cur.intact,cur.cfg⟩
  clear cur old
  suffices ∀ fuel : Nat, n ≤ k+fuel →
      ∃ m c, k+2*m ≤ n ∧ UserPauses i w e sig k b (k+2*m) c ∧
        (Resumed i w e sig start (k+2*m) c ∨
          ∃ d z o r, UserRoundTrip i w e sig (k+2*m) c d z o r ∧
            (n = k+2*m ∨ n = k+2*m+1)) from this (n-k) (by omega)
  intro fuel
  induction fuel generalizing k b with
  | zero =>
    intro hi
    refine ⟨0,b,lo,.nil _ _,?_⟩
    by_cases take : UserRun.TakeNmi (input e (raiseSignal (sig k) b))
    · obtain ⟨d,z,o,r,p⟩ := atUserTrip src.inv.2 (UserRun.at_prefix src) take
      exact .inr ⟨d,z,o,r,p,.inl (by omega)⟩
    · exact .inl ⟨src,take⟩
  | succ fuel ih =>
    intro hi
    by_cases take : UserRun.TakeNmi (input e (raiseSignal (sig k) b))
    · obtain ⟨d,z,o,r,p⟩ := atUserTrip src.inv.2 (UserRun.at_prefix src) take
      by_cases more : k+2 ≤ n
      · have next := p.nextBoundary src src.inv.2
        obtain ⟨m,y,bound,path,stop⟩ := ih more next (by omega)
        refine ⟨m+1,y,?_⟩
        rw [show k+2*(m+1) = k+2+2*m by omega]
        exact ⟨bound,.cons p path,stop⟩
      · exact ⟨0,b,lo,.nil _ _,.inr ⟨d,z,o,r,p,by omega⟩⟩
    · exact ⟨0,b,lo,.nil _ _,.inl ⟨src,take⟩⟩

end Kernel.Proofs.Direct.RunNmi
