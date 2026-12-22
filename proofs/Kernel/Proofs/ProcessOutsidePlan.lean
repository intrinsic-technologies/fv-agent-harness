import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {j k l t : Nat} {i : Fin 16} {P : Check} {R : Resume.Post}

def Preserves (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (k : Nat) (x : PlatformState) : Prop :=
  ∀ {l y}, Span e sig P k x l y → Update x.cpu.external y.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserves.of_step
    (step : ∀ {r a c o}, Edge e sig r a c o → P r a c o → Update a.cpu.external c.cpu.external) :
    Preserves e sig P k x := by
  intro l y path
  exact path.fold (fun _ c => Update x.cpu.external c.cpu.external)
    ⟨fun _ _ _ _ _ => rfl,id⟩ (fun _ _ _ _ old edge tick => old.trans (step edge tick))

theorem fromPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (lt : j < t) (plan : Resume.PrefixPlan e sig P (j+1) (traceWith e sig b (j+1)) R)
    (keep : Preserves e sig P (j+1) (traceWith e sig b (j+1)))
    (stop : ∀ {l y}, Span e sig P (j+1) (traceWith e sig b (j+1)) l y →
      R l y → ScheduleAt w e sig b j i l y) :
    Cut w e sig b j i t := by
  rcases plan t lt with ⟨l,y,path,hi,out⟩ | ⟨y,path⟩
  · have lo := path.fold (fun r _ => j < r) (Nat.lt_succ_self _)
      (fun _ _ _ _ prev _ _ => Nat.lt_succ_of_lt prev)
    have actual := (path.traced rfl ent.here.covered).2.1
    refine .inr ⟨l,y,lo,hi,actual,?_,stop path out⟩
    unfold Between
    rw [actual]
    exact keep path
  have actual := (path.traced rfl ent.here.covered).2.1
  left
  unfold Between
  rw [actual]
  exact keep path

omit [Kernel.Proofs.NetworkConfig] in
theorem toPoint (actual : traceWith e sig b k = x) (covered : CoveredPrefix e sig b k)
    (le : k ≤ t) (plan : Resume.PrefixPlan e sig P k x R) (keep : Preserves e sig P k x) :
    Between (traceWith e sig b) k t ∨ ∃ l, k ≤ l ∧ l < t ∧
      Between (traceWith e sig b) k l ∧ R l (traceWith e sig b l) := by
  have cut {l y} (path : Span e sig P k x l y) : Between (traceWith e sig b) k l := by
    unfold Between
    rw [actual,(path.traced actual covered).2.1]
    exact keep path
  rcases plan t le with ⟨l,y,path,hi,out⟩ | ⟨y,path⟩
  · rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact .inl (cut path)
    have lo := path.fold (fun r _ => k ≤ r) (Nat.le_refl _)
      (fun _ _ _ _ prev _ _ => Nat.le.step prev)
    exact .inr ⟨l,lo,lt,cut path,by rw [(path.traced actual covered).2.1]; exact out⟩
  exact .inl (cut path)

end Kernel.Proofs.Direct.ProcessOutside
