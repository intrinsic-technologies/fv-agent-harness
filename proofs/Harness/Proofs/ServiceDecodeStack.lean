import Harness.Proofs.ServiceDecodeHistoryOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open ToolsArgs (slotSP savedMemory savedIndex SavedLayout ReturnLayout LibLayout
  LibMemory WriteLayout CopyInput libSpill writePrefix)

variable {a : X86.State σ} {n : Nat} {m m' : σ} {c : Region} {x : Word} {b : UInt8}
  {xs : Bytes} {P : Nat → Prop}

def Room (s : X86.State σ) := 0x103ef1010 ≤ (stackPtr s).toNat ∧
  (stackPtr s).toNat+8 ≤ 0x103ff0000

def FrameRoom (s : X86.State σ) := 0x103ef1060 ≤ (stackPtr s).toNat ∧
  (stackPtr s).toNat+8 ≤ 0x103ff0000

section
omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ]
theorem FrameRoom.sp (h : FrameRoom s) (i : Nat) (hi : i ≤ 8) :
    (slotSP s i).toNat = (stackPtr s).toNat - i*8 := by
  unfold FrameRoom at h
  induction i with
  | zero => simp [slotSP]
  | succ i ih =>
    have prev := ih (by omega)
    have eight : (8 : Word).toNat = 8 := rfl
    rw [slotSP,sub_nat (by omega),prev]
    omega

def Spills (s : X86.State σ) (k j : Nat) :=
  (stackPtr s).toNat ≤ j+k*8 ∧ j < (stackPtr s).toNat

structure Dest (a : X86.State σ) (n : Nat) : Prop where
  area : Area (gpr a 7) n
  low : 0x10002e000 ≤ (gpr a 7).toNat
  apart : (gpr a 7).toNat + n + 8 ≤ (stackPtr a).toNat ∨
    (stackPtr a).toNat + 8 ≤ (gpr a 7).toNat

end
omit [Bindings] translation events [MemoryModel σ] in
theorem Dest.space (d : Dest a n) : (gpr a 7).toNat+n ≤ 0x103ff0000 := by
  have ok := d.area
  unfold Area at ok
  omega

section
omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ]
theorem Room.push (h : Room a) : (pushAddr a).toNat = (stackPtr a).toNat - 8 :=
  sub_nat (by have := h.1; change 8 ≤ _; omega)

end

variable [DataModel σ]

theorem Loaded.bytes (h : Loaded t.external) (d : Resident t.external x xs)
    (hx : Area x xs.length) : ByteSource t x xs := by
  refine ⟨fun i hi => h.read ?_,d⟩
  unfold Area at hx ⊢
  rw [bump_nat _ _ (by omega)]
  omega

theorem Loaded.put (h : Loaded a.external) (x : Word) (b : UInt8) (hx : Area x 1) :
    Resident (memStore a.external x b.toBitVec) x [b] := by
  intro i hi
  have hi' : i < 1 := hi
  obtain rfl : i = 0 := by omega
  rw [bump_zero]
  have w := memStore_read_self a.external x b.toBitVec (by decide) (h.write (t := a) hx).mem (h.write (t := a) hx).low 0 (by decide)
  rw [show x + BitVec.ofNat 64 0 = x by simp] at w
  exact w.trans (congrArg some ((show ∀ b : UInt8, storedByte b.toBitVec 0 = b by decide) b))

variable [Separate σ]

theorem Loaded.snoc (h : Loaded a.external) (input : Resident a.external x xs)
    (hx : Area x (xs.length+1)) (lo : 0x10002e000 ≤ x.toNat) :
    Resident (memStore a.external (bump x xs.length) b.toBitVec) x (xs ++ [b]) := by
  unfold Area at hx
  have nat := bump_nat x xs.length (by omega)
  have d := change a.external (bump x xs.length) b.toBitVec (by omega)
  exact (d.bytes input (by omega) (by unfold SpanAt; intros; omega)).append
    (h.put _ _ (by unfold Area; omega))

theorem changeSaved (h : FrameRoom s) (k : Nat) (hk : k ≤ 6) :
    Changed s.external (savedMemory s k) (Spills s k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    have sp := h.sp (k+1) (by omega)
    unfold FrameRoom at h
    rw [savedMemory]
    exact ((ih (by omega)).widen (by unfold Spills; intros; omega)).trans
      ((change _ _ _ (by omega)).widen (by unfold SpanAt Spills; intros; omega))

theorem savedValue (h : FrameRoom s) (l : Loaded s.external) (k : Nat) (hk : k ≤ 6)
    (i : Nat) (hi : i < k) :
    memLoad (savedMemory s k) (slotSP s (i+1)) 64 = gpr s (savedIndex i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have sp := h.sp (k+1) (by omega)
    have pos := h.sp (i+1) (by omega)
    have pre := (changeSaved h k (by omega)).live l
    unfold FrameRoom at h
    rw [savedMemory]
    by_cases last : i = k
    · subst i; exact pre.self (s := {s with external := savedMemory s k}) _ _ (.inr (.inl (by omega))) (by decide) (by decide)
    · exact ((change _ _ _ (by omega)).load _ _ (by omega)
        (by unfold SpanAt; intros; omega)).trans (ih (by omega) (by omega))

theorem restore (h : FrameRoom s) (l : Loaded s.external) (target : (stackTop s).toNat < memoryLimit σ)
    (d : Changed (savedMemory s 6) m P)
    (free : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ P j) :
    ReturnLayout s m := by
  have ch := changeSaved h 6 (by decide)
  have endMem := d.live (ch.live l)
  refine ⟨?_,?_,target⟩
  · intro i hi t eq
    have sp := h.sp (i+1) (by omega)
    have saved := savedValue h l 6 (by decide) i hi
    unfold FrameRoom at h
    subst m
    exact ⟨endMem.read (.inr (.inl (by omega))),(d.load _ _ (by omega)
      (fun j a b => free j (by omega) (by omega))).trans saved⟩
  · intro t eq
    subst m
    unfold FrameRoom at h
    refine ⟨endMem.read (.inr (.inl (by omega))),?_⟩
    change memLoad t.external (stackPtr s) 64 = memLoad s.external (stackPtr s) 64
    rw [d.load _ _ (by omega) (fun j a b => free j (by omega) (by omega)),
      ch.load _ _ (by omega) (by unfold Spills; intros; omega)]

theorem savedLayout (h : FrameRoom s) (l : Loaded s.external) (target : (stackTop s).toNat < memoryLimit σ)
    (found : c.found image) : SavedLayout c s := by
  refine ⟨restore h l target (Changed.refl (P := fun _ => False)) (by simp),?_,?_⟩
  · intro k hk t eq
    have ok : Loaded t.external := eq.symm ▸ (changeSaved h k (by omega)).live l
    have sp := h.sp (k+1) (by omega)
    unfold FrameRoom at h
    exact ok.write (.inr (.inl (by omega)))
  · intro k hk t eq
    have ok : Loaded t.external := eq.symm ▸ (changeSaved h k hk).live l
    exact ok.code found

theorem spill (h : Room a) : Changed a.external (libSpill a) (SpanAt (pushAddr a) 8) := by
  have := h.push
  unfold Room at h
  exact change _ _ _ (by omega)

theorem prefixChange (d : Dest a xs.length) (n : Nat) (le : n ≤ xs.length) :
    Changed (libSpill a) (writePrefix a xs n) (SpanAt (gpr a 7) n) := by
  have := d.space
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
    have out := now.snoc (a := {a with external := writePrefix a xs n}) (b := xs[n]) (ih (by omega)) (by
      unfold Area; rw [List.length_take]; omega) (by omega)
    rw [List.length_take,Nat.min_eq_left (by omega)] at out
    rw [writePrefix,List.getElem?_eq_getElem lt,Option.getD_some,List.take_succ_eq_append_getElem lt]
    exact out

theorem fullBytes (h : Room a) (l : Loaded a.external) (d : Dest a xs.length) :
    Resident (writePrefix a xs xs.length) (gpr a 7) xs := by
  simpa only [List.take_length] using prefixBytes h l d xs.length (Nat.le_refl _)

theorem libMemory (h : Room a) (l : Loaded a.external) (target : (stackTop a).toNat < memoryLimit σ)
    (f : c.found image) (d : Changed (libSpill a) m P)
    (off : ∀ j, (stackPtr a).toNat ≤ j+8 → j < (stackPtr a).toNat+8 → ¬ P j) :
    LibMemory c a m := by
  have pre := spill h
  have ok := d.live (pre.live l)
  have := h.push
  unfold Room at h
  refine ⟨?_,?_,target⟩
  · intro t eq; subst m; exact ok.code f
  · intro t eq; subst m
    refine ⟨ok.read (.inr (.inl (by omega))),?_,ok.read (.inr (.inl (by omega))),?_⟩
    · rw [d.load _ _ (by omega) (fun j a b => off j (by omega) (by omega))]
      exact l.self _ _ (.inr (.inl (by omega))) (by decide) (by decide)
    · rw [d.load _ _ (by omega) (fun j a b => off j (by omega) (by omega))]
      exact pre.load _ _ (by omega) (by unfold SpanAt; intros; omega)

theorem libLayout (h : Room a) (l : Loaded a.external) (target : (stackTop a).toNat < memoryLimit σ)
    (f : c.found image) : LibLayout c a := by
  refine ⟨libMemory h l target f (Changed.refl (P := fun _ => False)) (by simp),?_⟩
  have := h.push
  unfold Room at h
  exact l.write (.inr (.inl (by omega)))

theorem writeLayout (h : Room a) (l : Loaded a.external) (target : (stackTop a).toNat < memoryLimit σ)
    (f : c.found image) (d : Dest a xs.length) : WriteLayout c a xs := by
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

end JobChannel.HTTPS.Agent.ServiceElf.Decode
