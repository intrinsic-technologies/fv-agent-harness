import Kernel.Proofs.FlowCertAssemblyUserRequest
import Kernel.Proofs.AssemblyDriver
import Kernel.Proofs.RunServiceManaged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

variable {j m n : Nat} {S : Invariant}

structure UserTraceThrough (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k : Nat) (x : PlatformState) (n : Nat) : Prop where
  start : Here w e sig b k x
  history : Span e sig (UserRun.UserEdge w e sig b i) k x (n+1) (traceWith e sig b (n+1))
  cuts : ∀ t, k ≤ t → t ≤ n+1 →
    Here w e sig b t (traceWith e sig b t) ∧ Stop w e sig b t (traceWith e sig b t)

theorem UserTraceThrough.ofCuts (p : Here w e sig b k x)
    (history : Span e sig (UserRun.UserEdge w e sig b i) k x (n+1) (traceWith e sig b (n+1)))
    (path : Span e sig (fun t a _ _ => Here w e sig b t a ∧ Stop w e sig b t a ∧ Advance w e sig b t a)
      k x l (traceWith e sig b l)) (hi : n < l)
    (last : Here w e sig b l (traceWith e sig b l)) (cut : Stop w e sig b l (traceWith e sig b l)) :
    UserTraceThrough w e sig b i k x n := by
  refine ⟨p,history,?_⟩
  intro t lo limit
  rcases Nat.lt_or_eq_of_le (Nat.le_trans limit hi) with before | rfl
  · have h := (path.traced p.atIndex p.covered).2.2 t lo before
    exact ⟨h.1,h.2.1⟩
  · exact ⟨last,cut⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem firstDevice {up : Bool} (dev : if up then RunService.Managed e sig b 0 k x
    else RunService.Unused e sig b k x) :
    RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x := by
  cases up
  · exact .inl dev
  · change RunService.Managed e sig b 0 k x at dev
    exact .inr ⟨0,dev.toMarked⟩

theorem User.waitTrace (src : User w e sig b k x i) (p : Here w e sig b k x)
    (init : RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x)
    (history : Span e sig (UserRun.UserEdge w e sig b i) k x (n+1) (traceWith e sig b (n+1)))
    (waiting : (∃ l, n < l ∧ l ≤ n+2 ∧ RunNmi.UserPauses i w e sig k x l (traceWith e sig b l)) ∨
      ∃ m, m ≤ n ∧ RunNmi.UserPauses i w e sig k x m (traceWith e sig b m) ∧
        UserRun.Transition w e sig b m (traceWith e sig b m) i
          (traceWith e sig b (m+1)) (obsWith e sig b m) ∧
        UserRun.AtUser w sig (m+1) i (traceWith e sig b (m+1)) ∧
        regRax (traceWith e sig b (m+1)).cpu = 31 ∧
        ∃ l, n < l ∧ l ≤ n+2 ∧ RunNmi.UserPauses i w e sig (m+1) (traceWith e sig b (m+1))
          l (traceWith e sig b l)) :
    UserTraceThrough w e sig b i k x n := by
  rcases waiting with ⟨l,hi,_,pauses⟩ | ⟨m,le,before,load,cpu,_,l,hi,_,pauses⟩
  · obtain ⟨user,here,_,path⟩ := src.pauseSpan p init pauses
    exact .ofCuts p history path hi here (.user user)
  · obtain ⟨atLoad,first,armed,early⟩ := src.pauseSpan p init before
    have lo := early.fold (fun t _ => k ≤ t) (Nat.le_refl _)
      fun _ _ _ _ h _ _ => Nat.le.step h
    have log := (history.traced p.atIndex p.covered).2.2 m lo (Nat.lt_succ_of_le le)
    obtain ⟨moved,next,afterLoad⟩ :=
      atLoad.onInstruction first load log cpu (userDevice p.boot armed load)
    obtain ⟨user,here,_,later⟩ := next.pauseSpan afterLoad (initInstruction p.boot armed load) pauses
    exact .ofCuts p history ((early.snoc load.edge ⟨first,.user atLoad,moved⟩).trans later)
      hi here (.user user)

end Kernel.Proofs.Direct.Assembly
