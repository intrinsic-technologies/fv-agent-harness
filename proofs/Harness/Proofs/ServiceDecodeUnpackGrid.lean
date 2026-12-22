import Harness.Proofs.ServiceDecodeUnpackDispatch
import Harness.Proofs.ServiceDecodeUnpackZero
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

namespace Fields
variable {bits : BitVec 32} {ks : List Nat}

structure Index where
  bits : BitVec 32
  get : Nat → Nat

def empty : Index := ⟨0,fun _ => 0⟩

def put (f : Index) (k i : Nat) : Index :=
  ⟨f.bits ||| BitVec.twoPow 32 k,fun j => if j = k then i else f.get j⟩

def slot (x : Word) (k : Nat) := x + (BitVec.ofNat 64 k <<< (2 : Nat)) + 0

def Grid (m : σ) (x : Word) (f : Index) :=
  ∀ k, k < 20 → field32 m (slot x k) (f.get k)

variable {f : Index} {obj : Nat}

omit [Bindings] in
theorem slot_eq (x : Word) (k : Nat) : slot x k = bump x (k*4) := by
  rw [slot,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,BitVec.shiftLeft_eq_mul_twoPow,
    bump,BitVec.ofNat_mul]
  rfl

omit [Bindings] in
theorem slot_nat (h : x.toNat+80 ≤ 0x103ff0000) (hk : k < 20) :
    (slot x k).toNat = x.toNat + k*4 := by rw [slot_eq,bump_nat _ _ (by omega)]

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Grid.zero (h : Resident m x zeros) : Grid m x empty := by
  intro k hk
  have zero : Resident m (slot x k) (List.replicate 4 0) := by
    intro i hi
    rw [List.length_replicate] at hi
    have pos : k*4+i < zeros.length := by rw [zeros,List.length_replicate]; omega
    have atByte := h (k*4+i) pos
    rw [slot_eq,bump,bump]
    rw [bump,BitVec.ofNat_add,← BitVec.add_assoc] at atByte
    simp only [zeros,List.getElem_replicate] at atByte
    rw [List.getElem_replicate]
    exact atByte
  change Resident m (slot x k) [0,0,0,0] at zero
  exact BitVec.eq_of_toNat_eq (resident32 zero)

theorem Grid.move (h : Grid m x f) (d : Changed m m' P) (top : x.toNat+80 ≤ 0x103ff0000)
    (off : ∀ j, SpanAt x 80 j → ¬ P j) : Grid m' x f := by
  intro k hk
  have := slot_nat top hk
  exact (d.load _ _ (by omega) (fun j lo hi => off j (by unfold SpanAt; omega))).trans (h k hk)

theorem Grid.update (h : Grid m x f) (w : SlotWrite m m' (slot x k) i)
    (top : x.toNat+80 ≤ 0x103ff0000) (hk : k < 20) : Grid m' x (put f k i) := by
  intro j hj
  change field32 _ _ (if j = k then i else f.get j)
  split
  · next eq => subst j; exact w.value
  have := slot_nat top hk
  have := slot_nat top hj
  exact w.earlier (h j hj) (by omega) (by omega)

structure Saved (s : X86.State σ) (m : σ) (obj : Nat) (f : Index) : Prop where
  object : memLoad m (frameAt s 56) 64 = gpr s 7
  output : memLoad m (frameAt s 72) 64 = gpr s 6
  last : memLoad m (frameAt s 80) 64 = cell obj 4
  slots : Grid m (gpr s 6) f

structure Current (s : X86.State σ) (m : σ) (obj i : Nat) (f : Index) : Prop
    extends Saved s m obj f where
  bits : (memLoad m (frameAt s 48) 64).setWidth 32 = f.bits
  offset : memLoad m (frameAt s 64) 64 = rowIndex i

theorem Current.move (h : Current s m obj i f) (args : Args s)
    (d : Changed m m' (nested s)) : Current s m' obj i f := by
  have := args.above
  exact ⟨⟨(nestedRead args d (by decide)).trans h.object,
    (nestedRead args d (by decide)).trans h.output,(nestedRead args d (by decide)).trans h.last,
    h.slots.move d args.top (by unfold SpanAt nested; intros; omega)⟩,
    by rw [nestedRead args d (by decide),h.bits],(nestedRead args d (by decide)).trans h.offset⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
