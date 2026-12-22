import Harness.Proofs.ServiceHistoryCompare
import Harness.Spec.Service.HistoryField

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

structure View (m : σ) (cursor p : Word) (xs : Bytes) : Prop where
  stack : 0x103ef1000 ≤ cursor.toNat ∧ cursor.toNat + 12 ≤ 0x103ff0000
  query : 0x100de7db0 ≤ p.toNat ∧ p.toNat + xs.length ≤ 0x100fe7db0
  ptr : memLoad m cursor 64 = p
  len : memLoad m (cursor + 8) 32 = word32 xs.length
  data : Resident m p xs

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem View.next (v : View m x y xs) : (x+8).toNat = x.toNat + 8 :=
  addr x 8 (by have := v.stack; omega)

theorem View.read (v : View m x y xs) : Buffer m y xs :=
  ⟨.inr (.inr (.inr (by have := v.query; omega))),v.data⟩

theorem View.small (v : View m x y xs) : xs.length < 2^32 := by have := v.query; omega

theorem View.pointer (v : View m x y xs) : Writable x 8 := .inr (by have := v.stack; omega)

theorem View.count (v : View m x y xs) : Writable (x + 8) 4 :=
  .inr (by have := v.next; have := v.stack; omega)

end

theorem View.move (v : View m x y xs) (d : Delta m m' P)
    (off : ∀ j, x.toNat ≤ j → j < x.toNat + 12 → ¬P j)
    (query : ∀ j, y.toNat ≤ j → j < y.toNat + xs.length → ¬P j) :
    View m' x y xs := by
  have pos := v.next
  have lim := v.stack
  exact ⟨lim,v.query,(d.load _ _ (by omega) (by intros; apply off <;> omega)).trans v.ptr,
    (d.load _ _ (by omega) (by intros; apply off <;> omega)).trans v.len,(v.read.move d query).data⟩

theorem View.below (v : View m x y xs) (d : Delta m m' (Below s n))
    (room : Space s n) (above : (stackPtr s).toNat ≤ x.toNat) : View m' x y xs := by
  have q := v.query
  unfold Space at room
  exact v.move d (by unfold Below; intros; omega) (by unfold Below; intros; omega)

theorem View.update [Separate σ] (v : View m x y (xs ++ ys))
    (l : Layout m) (s : X86.State σ)
    (e : m' = memStore (memStore m x (y + word xs.length)) (x + 8) (word32 ys.length)) :
    View m' x (bump y xs.length) ys ∧ Delta m m' (Span x 12) := by
  have pos := v.next
  have hi := v.stack
  have q := v.query
  rw [List.length_append] at q
  have left := storeDelta m s (y + word xs.length) v.pointer
  have l' := left.live l
  have right := storeDelta (memStore m x (y + word xs.length)) s (word32 ys.length) v.count
  have d : Delta m m' (Span x 12) := by
    rw [e]
    exact (left.widen (by unfold Span; intros; omega)).trans
      (right.widen (by unfold Span; intros; omega))
  have py := addr y xs.length (by omega)
  refine ⟨⟨hi,by omega,?_,?_,?_⟩,d⟩
  · rw [e,right.load _ _ (by omega) (by unfold Span; intros; omega)]
    exact l.self s _ v.pointer (by decide) (by decide)
  · rw [e]; exact l'.self s _ v.count (by decide) (by decide)
  · exact d.bytes v.data.tail (by omega) (by unfold Span; intros; omega)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
