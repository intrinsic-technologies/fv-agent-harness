import Kernel.Proofs.ProcessPipeCallRead
import Kernel.Proofs.ProcessPipeCallCommit
import Kernel.Proofs.PrepQuietReadTables

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.PrepCopy hiding Copied
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {s : TraceStates} {j k d t n : Nat} {p : Rings.Pipe}
  {i : Fin 16} {x y : View} {sp ret : Addr} {m r : Ram}

def popped (s : TraceStates) (k d : Nat) (p : Rings.Pipe) (n : Nat) : List UInt8 :=
  List.ofFn fun a : Fin n => Rings.cell s (k+d) p
    ((Rings.front s k p d + a.val) % Rings.capacity)

theorem popCommit (live : Rings.live s k p (d+1)) (pos : 0 < n)
    (progress : Rings.count s (k+d) p = Rings.count s (k+(d+1)) p + n) :
    Commit s k (k+d) p false (popped s k d p n) := by
  refine ⟨by omega,?_⟩
  rw [Nat.add_sub_cancel_left]
  refine ⟨live,?_,?_⟩
  · intro empty
    have len := congrArg List.length empty
    simp only [popped,List.length_ofFn,List.length_nil] at len
    omega
  · simp only [Bool.false_eq_true,ite_false]
    rw [progress,Nat.add_sub_cancel_left]
    rfl

end Kernel.Proofs.Direct.ProcessPipeCall
