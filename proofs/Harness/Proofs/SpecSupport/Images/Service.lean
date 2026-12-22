import Harness.Spec.Images.Service
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
noncomputable section

namespace JobChannel.HTTPS.Agent.ServiceElf
open Kernel.Spec.Elf

abbrev count := Harness.Spec.Images.Service.count
abbrev atOffset := Harness.Spec.Images.Service.atOffset
abbrev image := Harness.Spec.Images.Service.image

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

theorem size : image.size = count := total count atOffset

theorem byte (n : Nat) : baByte image n = atOffset n := by
  rw [show image = materialize count atOffset from rfl,get]
  split
  · rfl
  · rename_i ge
    unfold atOffset Harness.Spec.Images.Service.atOffset
    rw [ite_eq_right ge]

end JobChannel.HTTPS.Agent.ServiceElf

namespace JobChannel.HTTPS.Agent.Witness
open Kernel.Spec.Elf

namespace Synthetic
abbrev count := ServiceElf.count
abbrev atOffset := ServiceElf.atOffset
abbrev image := ServiceElf.image
theorem size : image.size = count := ServiceElf.size
theorem byte (n : Nat) : baByte image n = atOffset n := ServiceElf.byte n
end Synthetic

def synthetic := Synthetic.image
end JobChannel.HTTPS.Agent.Witness
