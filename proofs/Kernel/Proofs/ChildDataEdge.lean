import Kernel.Proofs.ChildDataStore
import Kernel.Proofs.ChildDataVisit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
namespace Kernel.Proofs.Direct.ChildData
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (AwayFromWrite singleStore tailAt countKeep)

private theorem countOutside {s : TraceStates} {p : Fin 16} {a : Addr} {t n : Nat}
    (fr : Frame (AwayFromWrite a n) (s t).cpu.external (s (t+1)).cpu.external)
    (miss : a.toNat + n ≤ (Pipe.countAddr p).toNat ∨
      (Pipe.countAddr p).toNat + 4 ≤ a.toNat) :
    word s p (t+1) 16 = word s p t 16 := by
  have := Pipe.count_nat p
  rw [countEq,countEq]
  apply congrArg BitVec.toNat
  refine fr.load (a := Pipe.countAddr p) (n := 32) ⟨by omega,by omega,?_⟩
  intro b lo hi
  unfold AwayFromWrite FsRun.Records Window
  omega

theorem visitStore : VisitStore := by
  intro x y p i sp ret t a c o path staged room effect
  rintro s rfl rfl q change
  have addr := Pipe.count_nat p
  have other := Pipe.count_nat q
  cases effect with
  | still frame =>
    exact (change (by rw [countEq,countEq,countKeep frame])).elim
  | @put j r v _ _ _ _ pre post =>
    have data := Pipe.data_nat p
    have cell := Pipe.ring_nat p (Pipe.head y.ram p + Pipe.count y.ram p) j
    unfold tailAt at post
    have fr := singleStore pre post (by omega)
    exact (change (countOutside fr (by omega))).elim
  | @raise r _ _ _ written pre post =>
    by_cases eq : q = p
    · subst q
      exact ⟨path,y,r,staged,room,written,pre,post⟩
    have diff : q.val ≠ p.val := fun bad => eq (Fin.ext bad)
    unfold Pipe.writeRam at post
    have fr := singleStore pre post (by omega)
    exact (change (countOutside fr (by omega))).elim

end Kernel.Proofs.Direct.ChildData
