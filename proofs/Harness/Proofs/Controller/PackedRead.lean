import Harness.Proofs.Controller.FirstCode
import Harness.Spec.Images.Controller

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.Controller.Built

open JobChannel.Startup Kernel.Spec.Elf

private def materialize (length : Nat) (f : Nat → UInt8) :=
  ByteArray.mk (Array.ofFn (fun i : Fin length => f i.val))

private theorem total (length : Nat) (f : Nat → UInt8) :
    (materialize length f).size = length := by
  change (Array.ofFn (fun i : Fin length => f i.val)).size = _
  rw [Array.size_ofFn]

private theorem get (length : Nat) (f : Nat → UInt8) (n : Nat) :
    baByte (materialize length f) n = if n < length then f n else 0 := by
  unfold baByte
  split
  · rename_i lt
    have bound := lt
    rw [total] at bound
    rw [ite_eq_left bound,ByteArray.getElem_eq_getElem_data]
    simp only [materialize,Array.getElem_ofFn]
  · rename_i ge
    rw [total] at ge
    rw [ite_eq_right ge]

theorem size (ed : Edition) : (image ed).size = count ed := total (count ed) (atOffset ed)

theorem byte (ed : Edition) (n : Nat) : baByte (image ed) n = atOffset ed n := by
  rw [show image ed = materialize (count ed) (atOffset ed) from rfl,get]
  split
  · rfl
  · rename_i ge
    rw [atOffset,ite_eq_right ge]

end JobChannel.Controller.Built
