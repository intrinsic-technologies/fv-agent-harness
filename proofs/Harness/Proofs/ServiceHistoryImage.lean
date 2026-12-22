import Harness.Proofs.ServiceHistoryPolicy
import Harness.Proofs.Service.ElfBytes

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
namespace JobChannel.HTTPS.Agent.ServiceElf.History
open _root_.JobChannel.Harness Kernel.Spec.Elf

private def same : Nat → Bytes → Bool
  | _, [] => true
  | n, b :: bs => atOffset (0x1000 + n) == b && same (n+1) bs

private theorem pin {n : Nat} {bs : Bytes}
    (h : 0x27000 ≤ n ∧ n + bs.length ≤ 0x2d498 ∧ same n bs = true) :
    RoSlice n bs := by
  induction bs generalizing n with
  | nil => exact ⟨h.1,h.2.1,fun i => Fin.elim0 i⟩
  | cons b bs ih =>
    obtain ⟨lo,hi,eq⟩ := h
    refine ⟨lo,hi,?_⟩
    rw [same,Bool.and_eq_true,beq_iff_eq] at eq
    rw [List.length_cons] at hi
    have rest := ih (n := n+1) ⟨by omega,by omega,eq.2⟩
    rintro ⟨_ | i,bnd⟩
    · exact eq.1
    · have inside : i < bs.length := Nat.lt_of_succ_lt_succ bnd
      change atOffset (0x1000 + (n + (i+1))) = bs[i]
      rw [show n+(i+1) = n+1+i by omega]
      exact rest.2.2 ⟨i,inside⟩

theorem firstImage : RoSlice 0x28070 firstBytes := pin (by decide +kernel)
theorem controllerImage : RoSlice 0x282d0 controllerEnd := pin (by decide +kernel)
theorem providerImage : RoSlice 0x28a20 providerEnd := pin (by decide +kernel)

def nameOffset : Tool → Nat
  | .listDir => 0x274c2
  | .readFile => 0x274fe
  | .writeFile => 0x275e8
  | .stat => 0x27718
  | .chmod => 0x27000
  | .rename => 0x27165
  | .run => 0x27492

theorem nameImage (t : Tool) :
    RoSlice (nameOffset t) (literal t.name ++ [0]) ∧ 0 ∉ literal t.name := by
  cases t <;> decide +kernel

theorem stringImage :
    RoSlice 0x275be [34] ∧ RoSlice 0x27210 [92] ∧ RoSlice 0x2722d [117,48,48] ∧
    RoSlice 0x291d0 (literal "0123456789abcdef") := by decide +kernel

theorem recordImage :
    RoSlice 0x27030 (literal "}") ∧ RoSlice 0x2720c (literal "}]}") ∧
    RoSlice 0x27231
      (literal r#",{"type":"message","role":"assistant","content":[{"type":"output_text","text":"#) ∧
    RoSlice 0x27128 (literal r#",{"type":"function_call","call_id":"#) ∧
    RoSlice 0x2714c (literal r#","name":""#) ∧
    RoSlice 0x270eb (literal r#"","arguments":"#) ∧
    RoSlice 0x27669 (literal r#",{"type":"function_call_output","call_id":"#) ∧
    RoSlice 0x27314 (literal r#","output":"#) := by decide +kernel

end JobChannel.HTTPS.Agent.ServiceElf.History
