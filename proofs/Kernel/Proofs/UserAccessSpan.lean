import Kernel.Proofs.UserAccessTranslate

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86.Machine.Bindings.PhysicalAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure Span (i : Fin 16) (p : Address_Translation) (count : Nat) : Prop where
  cpl : p.translation_cpl = 3
  split : p.is_split_access = true →
    0 < p.translation1.size_in_bytes ∧ p.translation1.size_in_bytes < (count : Int)
  byte : ∀ j, j < count → (c6iMetalLayout.slotRange i).contains (physicalByteAddress p j)

variable {m : Ram} {i : Fin 16} {l p : Address_Translation} {n : Nat}

theorem secondAligned (l : Address_Translation) : (secondPageAccess l).linear_address.toNat % 4096 = 0 := by
  let v : BitVec 64 := l.linear_address
  change (v + BitVec.ofInt 64 (pageHeadBytes v)).toNat % 4096 = 0
  rw [pageHeadBytes_eq,BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem singleSpan {a : Addr} (page : Page i l.linear_address a) (size : l.num_bytes = n)
    (cpl : l.translation_cpl = 3) (fit : (l.linear_address.toNat : Int) % 4096 + l.num_bytes ≤ 4096) :
    Span i (singleTranslation l (userWB l a)) n := by
  refine ⟨cpl,?_,fun j hj => page.byte j (by omega)⟩
  intro eq
  contradiction

theorem splitSpan {a d : Addr} (first : Page i l.linear_address a)
    (second : Page i (secondPageAccess l).linear_address d)
    (size : l.num_bytes = n) (max : n ≤ 4096)
    (cpl : l.translation_cpl = 3) (cross : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes) :
    Span i (splitTranslation l (userWB (firstPageAccess l) a) (userWB (secondPageAccess l) d)) n := by
  refine ⟨cpl,?_,?_⟩
  · intro _
    change 0 < pageHeadBytes l.linear_address ∧ pageHeadBytes l.linear_address < (n : Int)
    rw [pageHeadBytes_eq]
    omega
  · intro j hj
    simp only [physicalByteAddress,splitTranslation,userWB,userTranslation,Walk.translated,
      firstPageAccess,Bool.true_and,pageHeadBytes_eq,Int.toNat_natCast,decide_eq_true_eq]
    split
    · apply second.byte
      rw [secondAligned]
      omega
    · apply first.byte
      omega

def retype (p : Address_Translation) (ty : Memory_Type) : Address_Translation :=
  {p with translation1 := {p.translation1 with memory_type := ty}}

theorem Span.retype (h : Span i p n) (ty : Memory_Type) : Span i (UserAccess.retype p ty) n :=
  ⟨h.cpl,h.split,h.byte⟩

theorem Span.check (h : Span i p (n/8)) (hn : n % 8 = 0) (s : BusCpu) :
    (checkTranslation (exception := Empty) p n).run s = (.ok (),s) := by
  unfold checkTranslation
  rw [specM_bind_run _ _ (byteCount_run_nat n hn s)]
  cases hs : p.is_split_access
  · rfl
  · obtain ⟨h1,h2⟩ := h.split hs
    simp only [Bool.true_and,Int.ofNat_eq_natCast]
    split
    · rename_i bad
      have := ((Bool.or_eq_true _ _).mp bad).imp of_decide_eq_true of_decide_eq_true
      omega
    · rfl

theorem Tables.access [inst : Bindings] (h : Tables m i) (hu : User l) (access : Memory_Access_Type)
    (size : l.num_bytes = n) (pos : 0 < n) (max : n ≤ 4096) (cpl : l.translation_cpl = 3) :
    (∃ (v : Addr) (reason : Bool), ∀ s : BusCpu, Attempt inst m i s →
      (Translate_Linear_To_Physical.interpreted l access).run s =
        (.error (pf v access reason),s)) ∨
    (∃ p, Span i p n ∧ p.translation1.memory_type = .Memory_Type_Write_Back ∧
      ∀ s : BusCpu, Attempt inst m i s →
        (Translate_Linear_To_Physical.interpreted l access).run s = (.ok p,s)) := by
  have hp : 0 < l.num_bytes := by omega
  by_cases cross : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes
  · rcases h.cross hu access hp cross with fault | ⟨a,d,first,second,run⟩
    · exact .inl fault
    · exact .inr ⟨_,splitSpan first second size max cpl cross,rfl,run⟩
  · have fit := Int.le_of_not_gt cross
    rcases h.single hu access hp fit with ⟨reason,fail⟩ | ⟨a,page,run⟩
    · exact .inl ⟨_,reason,fail⟩
    · exact .inr ⟨_,singleSpan page size cpl fit,rfl,run⟩

end Kernel.Proofs.Direct.UserAccess
