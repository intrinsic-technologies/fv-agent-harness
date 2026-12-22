import Kernel.Proofs.UserRunInterruption

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FaultDispatch (Owner)
open ProcessRun (Roles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b c : PlatformState} {i : Fin 16}

theorem AtUser.requestUntil (src : AtUser w sig k i c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c) (up : Bool)
    (dev : if up then RunService.Managed e sig b 0 k c else RunService.Unused e sig b k c)
    (owner : Owner i c) (roles : Roles (traceWith e sig b) k)
    (files : FsRun.Balanced c.cpu.external) (lo : k ≤ n) :
    (Span e sig (UserEdge w e sig b i) k c (n+1) (traceWith e sig b (n+1)) ∧
      ∃ l, n < l ∧ l ≤ n+2 ∧ RunNmi.UserPauses i w e sig k c l (traceWith e sig b l)) ∨
    ∃ m, m ≤ n ∧ RunNmi.UserPauses i w e sig k c m (traceWith e sig b m) ∧
      RunNmi.Resumed i w e sig b m (traceWith e sig b m) := by
  obtain ⟨fuel,bound⟩ : ∃ fuel, n < k + fuel := ⟨n+1,by omega⟩
  induction fuel generalizing k c with
  | zero => omega
  | succ fuel ih =>
    have now := src.sinceBoot hb path
    by_cases take : TakeNmi (input e (raiseSignal (sig k) c))
    · obtain ⟨d,z,o,r,trip⟩ := RunNmi.atUserTrip src (at_prefix now) take
      by_cases short : n < k + 2
      · exact .inl (src.interrupted hb path up dev owner roles files (.nil k c) trip (by omega))
      have pair : RunNmi.UserPauses i w e sig k c (k+2) z := .cons trip (.nil _ _)
      obtain ⟨head,old,dv,own,rs,bal,_⟩ := src.launchPauses hb path up dev owner roles files pair
      rcases ih old (path.trans trip.detour.span) dv own rs bal (by omega) (by omega) with
        ⟨hist,l,lt,le,rest⟩ | ⟨m,le,rest,ready⟩
      · exact .inl ⟨head.trans hist,l,lt,le,.cons trip rest⟩
      · exact .inr ⟨m,le,.cons trip rest,ready⟩
    · refine .inr ⟨k,lo,?_⟩
      rw [now.atIndex]
      exact ⟨.nil _ _,now,take⟩

end Kernel.Proofs.Direct.UserRun
