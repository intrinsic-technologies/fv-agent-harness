import Kernel.Proofs.ChildRowStore
import Kernel.Proofs.ChildRowLocal
import Kernel.Proofs.ChildDataEffect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (singleStore tailAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem LocalRowEdge.write {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {j : Nat} {start : PlatformState} {p : Fin 16} {n : Nat} {m : Ram}
    {t : Nat} {a c : PlatformState} {o : StepObs}
    (h : ChildData.Effect p n m t a c o) (room : (Pipe.count m p).toNat + n ≤ 4096) :
    LocalRowEdge w e sig j start t a c o := by
  rintro b _ _ rfl rfl q
  cases h with
  | still fr => exact .inl (recordsQuiet fr)
  | @put i r v priv pc lt written pre post =>
    by_cases eq : q = p
    · subst q
      exact .inr ⟨trivial,.inl ⟨priv,pc,putOfStore written (by omega) pre post⟩⟩
    have hd := Pipe.head_nat p
    have data := Pipe.data_nat p
    unfold tailAt at post
    have addr := Pipe.ring_nat p (Pipe.head m p + Pipe.count m p) i
    have fr := singleStore pre post (by omega)
    exact .inl (other fr (by omega) (by omega) eq)
  | @raise r priv pc reg written pre post =>
    by_cases eq : q = p
    · subst q
      refine .inr ⟨trivial,.inr (.inl ⟨priv,pc,?_,raiseOfStore written room pre post⟩)⟩
      rw [reg]
      rfl
    have hd := Pipe.head_nat p
    have cnt := Pipe.count_nat p
    have data := Pipe.data_nat p
    unfold Pipe.writeRam at post
    have fr := singleStore pre post (by omega)
    exact .inl (other fr (by omega) (by omega) eq)

end Kernel.Proofs.Direct.ChildRow
