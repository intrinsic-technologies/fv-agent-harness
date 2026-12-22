import Harness.Proofs.ServiceHistoryLeaves

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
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

open ToolsArgs (writePrefix)
def Dest (x : Word) (n : Nat) : Prop :=
  0x100166698 ≤ x.toNat ∧ x.toNat + n ≤ 0x1008a7744

omit [Bindings] in
theorem Dest.byte (dest : Dest x n) (lt : i < n) : Writable (bump x i) 1 := by
  unfold Dest at dest
  left; rw [addr _ _ (by omega)]; omega

theorem Layout.singleton (l : Layout s.external) (x : Word) (b : UInt8) (ok : Writable x 1) :
    Resident (memStore s.external x b.toBitVec) x [b] := by
  intro i hi
  have : i < 1 := hi
  obtain rfl : i = 0 := by omega
  have w := l.write (t := s) ok
  exact (memStore_read_self _ _ b.toBitVec (by decide) w.mem w.low 0 (by decide)).trans
    (congrArg some ((show ∀ c : UInt8, storedByte c.toBitVec 0 = c by decide) b))

variable [Separate σ]

theorem prefixDelta (dest : Dest (gpr a 7) xs.length) (le : n ≤ xs.length) :
    Delta (libSpill a) (writePrefix a xs n) (Span (gpr a 7) n) := by
  have lim := dest.2
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have pos := addr (gpr a 7) n (by omega)
    rw [writePrefix]
    exact ((ih (by omega)).widen (by unfold Span; intros; omega)).trans
      ((storeDelta _ a _ (dest.byte le)).widen (by unfold Span; intros; omega))

theorem prefixBytes (l : Layout (libSpill a)) (dest : Dest (gpr a 7) xs.length)
    (le : n ≤ xs.length) : Resident (writePrefix a xs n) (gpr a 7) (xs.take n) := by
  have lim := dest.2
  induction n with
  | zero => exact Resident.nil
  | succ n ih =>
    have lt : n < xs.length := le
    have pos := addr (gpr a 7) n (by omega)
    have change := storeDelta (writePrefix a xs n) a xs[n].toBitVec (dest.byte lt)
    have current := (prefixDelta dest (n := n) (by omega)).live l
    have size : (xs.take n).length = n := by rw [List.length_take]; omega
    have kept := change.bytes (ih (by omega)) (by omega) (by unfold Span; intros; omega)
    rw [writePrefix,List.getElem?_eq_getElem lt,Option.getD_some,List.take_succ_eq_append_getElem lt]
    apply kept.append
    rw [size]
    exact current.singleton (s := {a with external := writePrefix a xs n}) _ _ (dest.byte lt)

theorem Leaf.write (leaf : Leaf t a 0x1f j Ulib.memcpyCode) (l : Layout t.external)
    (dest : Dest (gpr a 7) xs.length) : ToolsArgs.WriteLayout Ulib.memcpyCode a xs := by
  have spill := leaf.spill.live l
  have done := prefixDelta dest (Nat.le_refl _)
  have mem := done.live spill
  have pos := leaf.space.push (by decide)
  have space := leaf.space
  have lim := dest.2
  unfold Space at space
  refine ⟨leaf.layout,?_,?_,?_,?_,leaf.layout.target⟩
  · intro i hi u eq
    have live : Layout u.external := eq.symm ▸ (prefixDelta dest hi).live spill
    exact live.code Ulib.memcpyFound
  · intro i hi u eq
    have live : Layout u.external := eq.symm ▸
      (prefixDelta dest (n := i) (by omega)).live spill
    exact live.write (dest.byte hi)
  · intro u eq
    have live : Layout u.external := eq.symm ▸ mem
    exact live.code Ulib.memcpyFound
  intro u eq
  have live : Layout u.external := eq.symm ▸ mem
  obtain ⟨_,bp,_,top⟩ := leaf.layout.slot { a with external := libSpill a } rfl
  refine ⟨live.read (.inl (.inr (by omega))),?_,live.read (.inl (.inr (by omega))),?_⟩
  · rw [eq,done.load _ _ (by omega) (by unfold Span; intros; omega)]; exact bp
  rw [eq,done.load _ _ (by omega) (by unfold Span; intros; omega)]; exact top

theorem copySource (l : Layout (libSpill a)) (dest : Dest (gpr a 7) xs.length)
    (src : Static (libSpill a) (gpr a 6) xs)
    (sep : (gpr a 6).toNat + xs.length ≤ (gpr a 7).toNat ∨
      (gpr a 7).toNat + xs.length ≤ (gpr a 6).toNat) : ToolsArgs.CopyInput a xs := by
  intro i hi t eq
  have d : Delta (libSpill a) t.external (Span (gpr a 7) i) :=
    eq.symm ▸ prefixDelta dest (by omega)
  have input := src.move d (by unfold Free Span; intros; omega)
  refine ⟨(d.live l).read (input.range.part hi),?_⟩
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  exact resident8 input.data i hi

def CopyWrites (t : X86.State σ) (x : Word) (n j : Nat) := Below t 16 j ∨ Span x n j

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
