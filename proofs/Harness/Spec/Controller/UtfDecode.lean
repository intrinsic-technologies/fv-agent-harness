import Harness.Spec.Controller.UtfEncode

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace JobChannel.Controller.UTF8

variable {x y z w : UInt8} {ys raw : Bytes}

theorem Scalar.encode (s : Scalar x y ys) :
    ∃ c, String.utf8EncodeChar c = x :: y :: ys := by
  have len := s.count
  have valid := s.checked
  rw [widthAfter,List.length_cons] at len
  match ys with
  | [] =>
    have hi : x.toNat < 224 := by
      rw [List.length_nil] at len
      split at len <;> try split at len
      all_goals omega
    exact twoChar s.low hi (valid _ (by simp))
  | [z] =>
    have size : 224 ≤ x.toNat ∧ x.toNat < 240 := by
      simp only [List.length_cons,List.length_nil] at len
      split at len <;> try split at len
      all_goals omega
    exact threeChar size.1 size.2 (valid _ (by simp)) (valid _ (by simp)) s.shortest3 s.scalar3
  | [z,w] =>
    have lo : 240 ≤ x.toNat := by
      simp only [List.length_cons,List.length_nil] at len
      split at len <;> try split at len
      all_goals omega
    exact fourChar lo s.high (valid _ (by simp)) (valid _ (by simp)) (valid _ (by simp))
      s.shortest4 s.scalar4
  | _::_::_::_ =>
    simp only [List.length_cons] at len
    split at len <;> try split at len
    all_goals omega

theorem Units.encode (s : Units raw) :
    0 ∉ raw ∧ ∃ cs : List Char, raw = cs.flatMap String.utf8EncodeChar := by
  induction s with
  | nil => exact ⟨by simp,[],rfl⟩
  | @ascii x tail lo hi _ ih =>
    obtain ⟨c,eq⟩ := asciiChar hi
    obtain ⟨zero,cs,rfl⟩ := ih
    exact ⟨by simp [zero,Ne.symm lo],c :: cs,by rw [List.flatMap_cons,eq]; rfl⟩
  | @more x y ys tail h _ ih =>
    obtain ⟨c,eq⟩ := h.encode
    obtain ⟨zero,cs,rfl⟩ := ih
    have nz : (0 : UInt8) ≠ x := by intro e; have l := h.low; rw [← e] at l; contradiction
    have notIn : 0 ∉ y :: ys := by
      intro mem
      have l := (h.checked 0 mem).1
      contradiction
    refine ⟨?_,c::cs,by rw [List.flatMap_cons,eq]; rfl⟩
    rw [List.mem_cons,List.mem_append]
    exact fun bad => bad.elim nz (fun mem => mem.elim notIn zero)

theorem Units.text (s : Units raw) : Harness.text raw = true := by
  obtain ⟨zero,cs,eq⟩ := s.encode
  have valid : ByteArray.IsValidUTF8 ⟨raw.toArray⟩ := by
    refine ⟨cs,?_⟩
    rw [eq,List.utf8Encode]
    exact congrArg ByteArray.mk (List.data_toByteArray (l := cs.flatMap String.utf8EncodeChar)).symm
  simp [Harness.text,zero,String.fromUTF8?,valid]

theorem text_iff : Harness.text raw = true ↔ Units raw := ⟨units,Units.text⟩

end JobChannel.Controller.UTF8
