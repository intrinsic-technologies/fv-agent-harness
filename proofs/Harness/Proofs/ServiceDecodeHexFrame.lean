import Harness.Proofs.ServiceDecodeHex
import Harness.Proofs.ServiceDecodeMemory

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools
open ToolsArgs (hex4 hex4_short hex4_eq HexResult)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t a u : X86.State σ} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}

structure HexSite (a : X86.State σ) : Prop where
  low : 0x103ef1008 ≤ (stackPtr a).toNat
  dest : (gpr a 6).toNat = (stackPtr a).toNat + 8 ∨ (gpr a 6).toNat = (stackPtr a).toNat + 12
  cursor : (stackPtr a).toNat+64 ≤ (gpr a 7).toNat
  top : (gpr a 7).toNat+24 ≤ 0x103ff0000

def HexArea (a : X86.State σ) (j : Nat) :=
  SpanAt (pushAddr a) 8 j ∨ SpanAt (gpr a 7+8) 8 j ∨ SpanAt (gpr a 6) 4 j

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem HexSite.push (h : HexSite a) :
    (pushAddr a).toNat = (stackPtr a).toNat - 8 := by
  have := h.low
  exact sub_nat (by change 8 ≤ _; omega)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem HexSite.current (h : HexSite a) :
    (gpr a 7+8).toNat = (gpr a 7).toNat + 8 := by
  have := h.top
  exact bump_nat _ 8 (by omega)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem HexSite.disjoint (h : HexSite a) (w : HexArea a j) : ¬ PrivateByte j := by
  have := h.push
  have := h.low
  have := h.current
  have := h.top
  have := h.dest
  have := h.cursor
  unfold PrivateByte
  unfold HexArea SpanAt at w
  omega

variable [Separate σ]

theorem afterChange (h : HexSite a) (k : Nat) :
    Changed a.external (afterDigits a k)
      (fun j => SpanAt (pushAddr a) 8 j ∨ SpanAt (gpr a 7+8) 8 j) := by
  have := h.push
  have := h.low
  have := h.cursor
  have := h.top
  have := h.current
  induction k with
  | zero =>
    rw [afterDigits]
    exact (change _ _ _ (by omega)).widen fun _ => Or.inl
  | succ k ih =>
    rw [afterDigits]
    exact ih.trans ((change _ _ _ (by omega)).widen fun _ => Or.inr)

theorem hexChange (h : HexSite a) (k : Nat) (v : Option Nat) :
    Changed a.external (hexStores a k v) (HexArea a) := by
  have d := (afterChange h k).widen (Q := HexArea a)
    (by intro j hj; exact hj.elim Or.inl (Or.inr ∘ Or.inl))
  cases v with
  | none => exact d
  | some v =>
    have := h.dest
    have := h.low
    have := h.cursor
    have := h.top
    have := h.current
    rw [hexStores]
    exact d.trans ((change _ _ _ (by omega)).widen fun _ => Or.inr ∘ Or.inr)

theorem finalChange (h : HexSite a) (xs : Bytes) :
    Changed a.external (finalHexMemory a xs) (HexArea a) := by
  unfold finalHexMemory
  split
  · exact .refl
  · exact hexChange h _ _

theorem afterCur (h : HexSite a) (l : Loaded a.external) (k : Nat) :
    memLoad (afterDigits a k) (gpr a 7+8) 64 = inputPtr a k := by
  have := h.push
  have := h.low
  have := h.cursor
  have := h.top
  have := h.current
  cases k with
  | zero =>
    simp only [afterDigits,inputPtr,BitVec.ofNat_eq_ofNat,BitVec.add_zero]
    exact (change _ _ _ (by omega)).load (gpr a 7+8) 64 (by omega) (by unfold SpanAt; intros; omega)
  | succ k =>
    rw [afterDigits]
    exact ((afterChange h k).live l).self (s := { a with external := afterDigits a k }) _ _ (.inr (.inl (by omega))) (by decide) (by decide)

theorem finalCur (h : HexSite a) (l : Loaded a.external) (xs : Bytes) :
    memLoad (finalHexMemory a xs) (gpr a 7+8) 64 =
      inputPtr a (xs.length - (hex4 xs).rest.length) := by
  unfold finalHexMemory
  split
  · rename_i short
    rw [hex4_short short]
    simp [inputPtr,startPtr]
  · have eq := afterCur h l (xs.length - (hex4 xs).rest.length)
    generalize (xs.length - (hex4 xs).rest.length) = k at eq ⊢
    cases (hex4 xs).written with
    | none => exact eq
    | some v =>
      have := h.dest
      have := h.low
      have := h.cursor
      have := h.top
      have := h.current
      rw [hexStores]
      exact ((change _ _ _ (by omega)).load _ _ (by omega)
        (by unfold SpanAt; intros; omega)).trans eq

theorem finalValue (h : HexSite a) (l : Loaded a.external)
    (yes : (hex4 xs).written = some n) :
    memLoad (finalHexMemory a xs) (gpr a 6) 32 = BitVec.ofNat 32 n := by
  have long : ¬ xs.length < 4 := by
    intro short; rw [hex4_short short] at yes; contradiction
  have := h.dest
  have := h.low
  have := h.cursor
  have := h.top
  have := h.current
  rw [finalHexMemory,ite_eq_right long,yes,hexStores]
  let k := xs.length - (hex4 xs).rest.length
  exact ((afterChange h k).live l).self (s := { a with external := afterDigits a k }) _ _ (.inr (.inl (by omega))) (by decide) (by decide)

theorem afterSpill (h : HexSite a) (l : Loaded a.external) (k : Nat) :
    memLoad (afterDigits a k) (pushAddr a) 64 = gpr a 5 := by
  have := h.push
  have := h.low
  have := h.cursor
  have := h.top
  have := h.current
  induction k with
  | zero =>
    rw [afterDigits]
    exact l.self _ _ (.inr (.inl (by omega))) (by decide) (by decide)
  | succ k ih =>
    rw [afterDigits]
    exact ((change _ _ _ (by omega)).load _ _ (by omega)
      (by unfold SpanAt; intros; omega)).trans ih

theorem hexSpill (h : HexSite a) (l : Loaded a.external) (k : Nat) (v : Option Nat) :
    memLoad (hexStores a k v) (pushAddr a) 64 = gpr a 5 := by
  cases v with
  | none => exact afterSpill h l k
  | some v =>
    have := h.push
    have := h.dest
    have := h.low
    have := h.cursor
    have := h.top
    have := h.current
    rw [hexStores]
    exact ((change _ _ _ (by omega)).load _ _ (by omega)
      (by unfold SpanAt; intros; omega)).trans (afterSpill h l k)

theorem hexLayout (h : HexSite a) (l : Loaded a.external)
    (src : Resident a.external (startPtr a) xs)
    (lower : 0x100fe7db0 ≤ (startPtr a).toNat)
    (upper : (startPtr a).toNat + xs.length ≤ 0x1013e7db0)
    (last : memLoad a.external (gpr a 7+16) 64 = inputPtr a xs.length)
    (target : (stackTop a).toNat < memoryLimit σ) : HexLayout a xs := by
  have push := h.push
  have dest := h.dest
  have := h.low
  have := h.cursor
  have := h.top
  have := h.current
  have plus : (gpr a 7+16).toNat = (gpr a 7).toNat+16 := bump_nat _ 16 (by omega)
  refine ⟨l.read (.inr (.inl (by omega))),l.read (.inr (.inl (by omega))),?_,by omega,
    l.read (.inr (.inl (by omega))),l.write (.inr (.inl (by omega))),?_,?_,?_,?_,?_,target⟩
  · rw [last,inputPtr,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  · intro k _ t eq
    have ok : Loaded t.external := eq.symm ▸ (afterChange h k).live l
    exact ok.code hexFound
  · intro k _ t eq
    have ok : Loaded t.external := eq.symm ▸ (afterChange h k).live l
    exact ok.write (.inr (.inl (by omega)))
  · intro k _ b atK t eq
    have hk := List.getElem?_eq_some_iff.mp atK
    obtain ⟨lt,rfl⟩ := hk
    have d := afterChange h (k+1)
    have ok : Loaded t.external := eq.symm ▸ d.live l
    have read := d.bytes src (by omega) (by unfold SpanAt; intros; omega)
    have nat : (inputPtr a k).toNat = (startPtr a).toNat+k := bump_nat _ _ (by omega)
    exact ⟨ok.read (.inl (by omega)),by rw [eq]; exact resident8 read k lt⟩
  · intro t eq
    have ok : Loaded t.external := eq.symm ▸ (afterChange h 4).live l
    exact ok.write (.inr (.inl (by omega)))
  · intro k _ result t eq
    have d := hexChange h k result
    have ok : Loaded t.external := eq.symm ▸ d.live l
    refine ⟨ok.code hexFound,ok.read (.inr (.inl (by omega))),ok.read (.inr (.inl (by omega))),?_,?_⟩
    · rw [eq]; exact hexSpill h l _ _
    · rw [eq]
      exact d.load _ _ (by omega) (by unfold HexArea SpanAt; intros; omega)

structure HexDone (s t : X86.State σ) (xs : Bytes) : Prop where
  run : HexReturn s t xs
  writes : Changed s.external t.external (HexArea s)
  cursor : memLoad t.external (gpr s 7 + 8) 64 =
    inputPtr s (xs.length - (hex4 xs).rest.length)
  out : ∀ n tail, codeUnit xs = some (n,tail) →
    memLoad t.external (gpr s 6) 32 = BitVec.ofNat 32 n
  outside : ∀ x : Word, PrivateByte x.toNat →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

end JobChannel.HTTPS.Agent.ServiceElf.Decode
