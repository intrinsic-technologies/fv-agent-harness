import Harness.Proofs.ServiceHistoryFirstCopy

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}
variable {pat : Bytes} {p : Word}

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem short (lt : xs.length < pat.length) : eat xs pat = none := by
  have bad : xs.take pat.length ≠ pat := by
    intro e
    have eq := congrArg List.length e
    rw [List.length_take] at eq; omega
  rw [eat,ite_eq_right bad]

theorem eatNone (ne : xs.take pat.length ≠ pat) : eat xs pat = none := by
  rw [eat,ite_eq_right ne]

theorem eatSome (same : xs.take pat.length = pat) : eat xs pat = some (xs.drop pat.length) := by
  rw [eat,ite_eq_left same]

theorem takeStatic (src : Static m x xs) (n : Nat) : Static m x (xs.take n) :=
  ⟨src.toBuffer.take n,by have := src.low; rw [List.length_take]; omega⟩

theorem tailStatic (src : Static m x (xs ++ ys)) : Static m (bump x xs.length) ys := by
  have sz := src.low
  rw [List.length_append] at sz
  exact ⟨src.toBuffer.tail,by rw [addr _ _ (by omega)]; omega⟩

theorem sameSize {n : Nat} (a : xs.length < 2^32) (b : n < 2^32) :
    (word32 xs.length == word32 n) = decide (xs.length = n) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,natWord32 a,natWord32 b]

end

variable [StackModel σ] [Separate σ]

theorem compare (h : Guarded .send code s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, Pushed t u 0x9e (pcAt j))
    (src : Static t.external (gpr t 7) xs) (patSrc : Static t.external (gpr t 6) pat)
    (enough : pat.length ≤ xs.length) (count : gpr t 2 = word pat.length)
    (target : (pcAt j).toNat < 0x100100000 := by decide) :
    ∃ u, Guarded .send code s u j ∧ CallResult code t u j (Below t 16) ∧
      (dword u 0 == 0) = decide (xs.take pat.length = pat) := by
  have len : (xs.take pat.length).length = pat.length := by rw [List.length_take]; omega
  obtain ⟨u,call,ok⟩ := h.compare push (takeStatic src pat.length) patSrc (by rw [len,count]) len target
  refine ⟨u,h.lib call (by decide),call,Bool.eq_iff_iff.mpr ?_⟩
  rw [beq_iff_eq,decide_eq_true_eq]; exact ok

theorem literalCall (h : Guarded .send code s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, Pushed t u 0x9e (pcAt j))
    (ro : Constants s.external) (src : Static t.external (gpr t 7) xs) (pin : RoSlice n pat)
    (ptr : gpr t 6 = pcAt n) (enough : pat.length ≤ xs.length) (count : gpr t 2 = word pat.length)
    (target : (pcAt j).toNat < 0x100100000 := by decide) :
    ∃ u, Guarded .send code s u j ∧ CallResult code t u j (Below t 16) ∧
      (dword u 0 == 0) = decide (xs.take pat.length = pat) := by
  have patSrc : Static t.external (gpr t 6) pat := by
    rw [ptr]; exact (h.constants ro).static pin
  exact compare h push src patSrc enough count target

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
