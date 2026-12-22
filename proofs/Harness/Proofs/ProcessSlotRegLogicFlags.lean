import Harness.Proofs.ProcessSlotRegLogicCommon
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Shl.Operation
import X86Proofs.Instructions.Shr.Operation
import X86Proofs.Instructions.Sar.Operation
import X86Proofs.Instructions.Rol.Operation
import X86Proofs.Instructions.Bt.Operation

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Harness.Proofs.ProcessSlotTransport.RegLogic
open X86 X86Proofs
variable {σ τ : Type} {s : X86.State σ} {u : X86.State τ}
  {known : Nat → Bool} {n : Nat}

theorem Flags.logic (r : BitVec n) :
    Flags known (logicKnown known) (some (testFlags r)) (some (testFlags r)) := by
  refine .set (fun h => h) ?_
  intro i hi d
  obtain ⟨bit,hk⟩ := hi
  simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
  rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨rfl,rfl⟩ | exact absurd rfl d | simp [logicKnown] at hk

theorem Flags.unchanged (h : RegAgree known s u) :
    Flags known known (some (.ofStatusFlags (.ofRFLAGS s.RFLAGS)))
      (some (.ofStatusFlags (.ofRFLAGS u.RFLAGS))) := by
  refine .set (fun v => v) ?_
  intro i hi d
  have eq := h.flags i hi
  have bit := hi.1
  simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
  rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨congrArg some eq,rfl⟩ | exact absurd rfl d

private theorem shiftResult {c : Nat} (nz : c ≠ 0) (cf pf zf sf ov : Bool) :
    Flags known (shiftKnown known c)
      (some ⟨some cf,some pf,none,some zf,some sf,if c = 1 then some ov else none⟩)
      (some ⟨some cf,some pf,none,some zf,some sf,if c = 1 then some ov else none⟩) := by
  refine .set (fun v => by simpa [shiftKnown] using v) ?_
  intro i hi d
  obtain ⟨bit,hk⟩ := hi
  simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
  rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨rfl,rfl⟩ | exact absurd rfl d | simp [shiftKnown,nz] at hk
  rw [ite_eq_left hk]
  exact ⟨rfl,rfl⟩

theorem Flags.shl (h : RegAgree known s u) (c : Nat) (x : BitVec n) :
    Flags known (shiftKnown known c) (some (shlFlags (.ofRFLAGS s.RFLAGS) c x))
      (some (shlFlags (.ofRFLAGS u.RFLAGS) c x)) := by
  by_cases z : c = 0
  · subst c
    exact Flags.unchanged h
  simp only [shlFlags, ite_eq_right z]
  exact shiftResult z _ _ _ _ _

theorem Flags.shr (h : RegAgree known s u) (c : Nat) (x : BitVec n) :
    Flags known (shiftKnown known c) (some (shrFlags (.ofRFLAGS s.RFLAGS) c x))
      (some (shrFlags (.ofRFLAGS u.RFLAGS) c x)) := by
  by_cases z : c = 0
  · subst c
    exact Flags.unchanged h
  simp only [shrFlags, ite_eq_right z]
  exact shiftResult z _ _ _ _ _

theorem Flags.sar (h : RegAgree known s u) (c : Nat) (x : BitVec n) :
    Flags known (shiftKnown known c) (some (sarFlags (.ofRFLAGS s.RFLAGS) c x))
      (some (sarFlags (.ofRFLAGS u.RFLAGS) c x)) := by
  by_cases z : c = 0
  · subst c
    exact Flags.unchanged h
  simp only [sarFlags, ite_eq_right z]
  exact shiftResult z _ _ _ _ _

theorem Flags.rol (h : RegAgree known s u) (c : Nat) (x : BitVec n) :
    Flags known (rolKnown known c) (some (rolFlags (.ofRFLAGS s.RFLAGS) c x))
      (some (rolFlags (.ofRFLAGS u.RFLAGS) c x)) := by
  by_cases z : c = 0
  · subst c
    exact Flags.unchanged h
  simp only [rolFlags, ite_eq_right z]
  refine .set (fun v => by simpa [rolKnown,z] using v) ?_
  intro i hi d
  obtain ⟨bit,hk⟩ := hi
  simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
  rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,rfl⟩
  · exact ⟨congrArg some (h.flags 2 ⟨by decide,by simpa [rolKnown,z] using hk⟩),rfl⟩
  · exact ⟨congrArg some (h.flags 4 ⟨by decide,by simpa [rolKnown,z] using hk⟩),rfl⟩
  · exact ⟨congrArg some (h.flags 6 ⟨by decide,by simpa [rolKnown,z] using hk⟩),rfl⟩
  · exact ⟨congrArg some (h.flags 7 ⟨by decide,by simpa [rolKnown,z] using hk⟩),rfl⟩
  · exact absurd rfl d
  · simp [rolKnown,z] at hk
    rw [ite_eq_left hk]
    exact ⟨rfl,rfl⟩

theorem Flags.bt (h : RegAgree known s u) (x y : BitVec n) :
    Flags known (btKnown known) (some (btFlags (.ofRFLAGS s.RFLAGS) x y))
      (some (btFlags (.ofRFLAGS u.RFLAGS) x y)) := by
  refine .set (fun v => v) ?_
  intro i hi d
  obtain ⟨bit,hk⟩ := hi
  simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
  rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,rfl⟩
  · simp [btKnown] at hk
  · simp [btKnown] at hk
  · exact ⟨congrArg some (h.flags 6 ⟨by decide,hk⟩),rfl⟩
  · simp [btKnown] at hk
  · exact absurd rfl d
  · simp [btKnown] at hk

end Harness.Proofs.ProcessSlotTransport.RegLogic
