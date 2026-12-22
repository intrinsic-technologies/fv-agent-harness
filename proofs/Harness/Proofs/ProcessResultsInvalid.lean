import Harness.Proofs.ProcessResultsInvalidHead
import Harness.Proofs.ProcessResultsInvalidWidth
import Harness.Proofs.ProcessResultsInvalidSpecial
import Harness.Proofs.ProcessResultsInvalidTrail
import Harness.Proofs.ProcessResultsOutput
import Harness.Proofs.Controller.UtfRejectShort

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller.UTF8 (widthAfter Scalar Units enoughBytes)

namespace Invalid
variable {s origin : CPU} {x : UInt8} {xs : Bytes}

private theorem high : ∀ b : UInt8, 128 ≤ b.toNat →
    ((b.toBitVec.setWidth 64).setWidth 8).msb = true := by decide +kernel

private theorem multibyte (h : Lead origin s 0x340 x xs)
    (image : Loaded origin.external) (guard : Guard origin s) (flag : octet s 6 = 1) :
    Rejected origin ∨ ∃ y ys rest t, xs = (y :: ys) ++ rest ∧
      Scalar x y ys ∧ Scan origin t 0x310 rest := by
  rcases classify h guard flag with bad | ⟨lo,hi,a,head,width,ga,fa⟩
  · exact .inl bad
  by_cases short : xs.length < widthAfter x
  · exact .inl (truncated head width ga fa short)
  obtain ⟨y,ys,rest,eq,size⟩ := enoughBytes (Nat.le_of_not_gt short)
  rw [eq] at head
  rw [← size] at width
  obtain ⟨b,hb,n,lead,gb,fb⟩ := reserveBytes head width ga fa
  rcases checkSpecial hb image lead gb fb with bad | ⟨ranges,c,hc,same⟩
  · exact .inl bad
  rcases checkTrail hc (by rw [dword,same]; exact n) image (by rw [dword,same]; exact gb.count)
    with bad | ⟨checked,t,tail⟩
  · exact .inl bad
  exact .inr ⟨y,ys,rest,t,eq,⟨lo,hi,size,checked,ranges.shortest3,ranges.scalar3,
    ranges.shortest4,ranges.scalar4⟩,tail⟩

theorem scan (h : Scan origin s 0x310 xs) (image : Loaded origin.external)
    (n : Nat) (bound : xs.length ≤ n) : Rejected origin ∨ Units xs := by
  induction n generalizing xs s with
  | zero =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    subst xs
    exact .inr .nil
  | succ n ih =>
    cases xs with
    | nil => exact .inr .nil
    | cons x xs =>
      rcases readLead h image with bad | ⟨nz,a,lead,g,f⟩
      · exact .inl bad
      by_cases lo : x.toNat < 128
      · rw [asciiCheck x lo,ite_eq_right (by decide : false ≠ true)] at lead
        obtain ⟨t,next⟩ := asciiByte lead
        exact (ih next (Nat.le_of_succ_le_succ bound)).imp_right (Units.ascii nz lo)
      rw [high x (Nat.le_of_not_gt lo),ite_eq_left rfl] at lead
      rcases multibyte lead image g f with bad | ⟨y,ys,rest,t,eq,unit,next⟩
      · exact .inl bad
      rw [eq,List.length_cons,List.length_append] at bound
      rw [eq]
      exact (ih next (by omega)).imp_right (Units.more unit)

end Invalid

theorem rejectsInvalidText : RejectsInvalidText := by
  intro s xs site buf invalid
  have bound := buf.bound
  have area : Area replyBufferAddr xs.length := by
    have addr : replyBufferAddr.toNat = 0x10002c200 := rfl
    exact Or.inl ⟨by omega,by omega⟩
  obtain ⟨a,head⟩ := Scan.start site buf.image buf.pointer buf.length area buf.data (by omega)
  rcases Invalid.scan head buf.image xs.length (Nat.le_refl _) with bad | units
  · exact bad
  have valid := Controller.UTF8.text_iff.mpr units
  rw [invalid] at valid
  contradiction

theorem invalidText : InvalidText := rejectsInvalidText

end JobChannel.HTTPS.Agent.ProcessResults
