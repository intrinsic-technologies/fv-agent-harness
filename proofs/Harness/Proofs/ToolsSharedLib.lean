import Harness.Proofs.ToolsSharedStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}

structure Dest (a : CPU) (n : Nat) : Prop where
  area : Area (gpr a 7) n
  low : 0x10000c000 ≤ (gpr a 7).toNat
  apart : (gpr a 7).toNat + n + 8 ≤ (stackPtr a).toNat ∨
    (stackPtr a).toNat + 8 ≤ (gpr a 7).toNat

theorem Dest.space (d : Dest a n) : (gpr a 7).toNat+n ≤ 0x103ff0000 := by
  have ok := d.area
  unfold Area at ok
  omega

theorem Room.push (h : Room a) : (pushAddr a).toNat = (stackPtr a).toNat - 8 :=
  sub_nat (by have := h.1; change 8 ≤ _; omega)

theorem spill (h : Room a) : Changed a.external (libSpill a) (SpanAt (pushAddr a) 8) := by
  have := h.push
  unfold Room at h
  exact change _ _ _ (by omega)

theorem prefixChange (d : Dest a xs.length) (n : Nat) (le : n ≤ xs.length) :
    Changed (libSpill a) (writePrefix a xs n) (SpanAt (gpr a 7) n) := by
  have area := d.area
  unfold Area at area
  have := d.low
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have eq := bump_nat (gpr a 7) n (by omega)
    rw [writePrefix]
    refine ((ih (by omega)).widen (by unfold SpanAt; intros; omega)).trans ?_
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt; intros; omega)

theorem prefixBytes (h : Room a) (l : Loaded a.external) (d : Dest a xs.length)
    (n : Nat) (le : n ≤ xs.length) :
    Resident (writePrefix a xs n) (gpr a 7) (xs.take n) := by
  have := d.low
  have area := d.area
  unfold Area at area
  induction n with
  | zero => simp only [List.take_zero]; exact Resident.nil
  | succ n ih =>
    have lt : n < xs.length := le
    have now := (prefixChange d n (by omega)).live ((spill h).live l)
    have out := now.snoc (b := xs[n]) (ih (by omega)) (by
      unfold Area; rw [List.length_take]; omega) (by omega)
    rw [List.length_take,Nat.min_eq_left (by omega)] at out
    rw [writePrefix,List.getElem?_eq_getElem lt,Option.getD_some,List.take_succ_eq_append_getElem lt]
    exact out

theorem fullBytes (h : Room a) (l : Loaded a.external) (d : Dest a xs.length) :
    Resident (writePrefix a xs xs.length) (gpr a 7) xs := by
  simpa only [List.take_length] using prefixBytes h l d xs.length (Nat.le_refl _)

theorem libMemory (h : Room a) (l : Loaded a.external) (target : (stackTop a).toNat < memoryLimit Mem)
    (f : c.found ToolsElf.image) (d : Changed (libSpill a) m P)
    (off : ∀ j, (stackPtr a).toNat ≤ j+8 → j < (stackPtr a).toNat+8 → ¬ P j) :
    LibMemory c a m := by
  have pre := spill h
  have ok := d.live (pre.live l)
  have := h.push
  unfold Room at h
  refine ⟨?_,?_,target⟩
  · intro t eq; subst m; exact ok.code f
  · intro t eq; subst m
    refine ⟨ok.read (.inr (by omega)),?_,ok.read (.inr (by omega)),?_⟩
    · rw [d.load _ _ (by omega) (fun j a b => off j (by omega) (by omega))]
      exact l.self _ _ (.inr (by omega)) (by decide) (by decide)
    · rw [d.load _ _ (by omega) (fun j a b => off j (by omega) (by omega))]
      exact pre.load _ _ (by omega) (by unfold SpanAt; intros; omega)

theorem libLayout (h : Room a) (l : Loaded a.external) (target : (stackTop a).toNat < memoryLimit Mem)
    (f : c.found ToolsElf.image) : LibLayout c a := by
  refine ⟨libMemory h l target f (Changed.refl (P := fun _ => False)) (by simp),?_⟩
  have := h.push
  unfold Room at h
  exact l.write (.inr (by omega))

theorem writeLayout (h : Room a) (l : Loaded a.external) (target : (stackTop a).toNat < memoryLimit Mem)
    (f : c.found ToolsElf.image) (d : Dest a xs.length) : WriteLayout c a xs := by
  have pre := (spill h).live l
  have area := d.area
  have := d.apart
  unfold Area at area
  refine ⟨libLayout h l target f,?_,?_,
    libMemory h l target f (prefixChange d _ (Nat.le_refl _)) (by unfold SpanAt; intros; omega)⟩
  · intro i hi t eq
    have ok : Loaded t.external := eq.symm ▸ (prefixChange d i hi).live pre
    exact ok.code f
  · intro i hi t eq
    have ok : Loaded t.external := eq.symm ▸ (prefixChange d i (by omega)).live pre
    exact ok.write (by unfold Area; rw [bump_nat _ _ (by omega)]; omega)

theorem copyInput (h : Room a) (l : Loaded a.external) (d : Dest a xs.length)
    (input : Resident (libSpill a) (gpr a 6) xs) (area : Area (gpr a 6) xs.length)
    (off : (gpr a 6).toNat + xs.length ≤ (gpr a 7).toNat ∨
      (gpr a 7).toNat + xs.length ≤ (gpr a 6).toNat) :
    CopyInput a xs := by
  intro i hi t eq
  have ch := prefixChange d i (by omega)
  have ok : Loaded t.external := eq.symm ▸ ch.live ((spill h).live l)
  unfold Area at area
  have bytes := ch.bytes input (by omega) (by unfold SpanAt; intros; omega)
  refine ⟨ok.read (by unfold Area; rw [bump_nat _ _ (by omega)]; omega),?_⟩
  rw [eq,List.getElem?_eq_getElem hi,Option.getD_some]
  exact resident8 bytes i hi

theorem readOnly (l : Loaded t.external) (pos : Nat) (endPos : pos + xs.length ≤ 0x8670)
    (check : ∀ i : Fin xs.length, ToolsElf.atOffset (0x4000+(pos+i.val)) = xs[i.val]) :
    ByteSource t (bump 0x100003000 pos) xs := by
  have base : (0x100003000 : Word).toNat = 0x100003000 := rfl
  refine l.bytes ?_ (.inl (by rw [bump_nat _ _ (by omega)]; omega))
  intro i hi
  rw [← bump_add,l.ro _ (by omega),ToolsElf.byte,check ⟨i,hi⟩]

theorem Loaded.work (l : Loaded t.external) : ByteSource t workPtr workWord :=
  readOnly l 0x2e8 (by decide) (by decide +kernel)

theorem Loaded.keyword (l : Loaded t.external) (key : KeywordAt x xs) : CStringAt t x xs := by
  cases key with
  | first tool =>
    cases tool <;> first
    | exact ⟨readOnly l 0x1a5 (by decide) (by decide +kernel),by decide⟩
    | exact ⟨readOnly l 0x96 (by decide) (by decide +kernel),by decide⟩
  | content => exact ⟨readOnly l 0xfd (by decide) (by decide +kernel),by decide⟩
  | mode => exact ⟨readOnly l 0x2c3 (by decide) (by decide +kernel),by decide⟩
  | toKey => exact ⟨readOnly l 0xd1 (by decide) (by decide +kernel),by decide⟩

end JobChannel.HTTPS.Agent.ToolsShared
