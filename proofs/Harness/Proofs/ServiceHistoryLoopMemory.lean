import Harness.Proofs.ServiceHistoryCallFields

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

variable {items : List Item} {slots : List Nat}

structure Batch (m : σ) (state : History.State) (items : List Item) (body : Bytes) : Prop where
  seen : Seen m state.seen
  pending : Pending m items
  hist : HistoryBytes m body

structure Locals (s : X86.State σ) (m : σ) (i : Nat) : Prop where
  record : Cell s m 10 (actionPtr i + 12)
  index : Cell s m 11 (word i)
  base : Cell s m 12 Routine.send.input

def Writing (s : X86.State σ) (j : Nat) :=
  Scratch s j ∨ (0x100466730 ≤ j ∧ j < 0x100866740)

theorem Locals.move (a : Locals s m i) (d : Delta m m' (Writing s)) (sp : Space s 320) :
    Locals s m' i := by
  have same (k : Nat) (valid : Slot k) (x : Word) (v : Cell s m k x) : Cell s m' k x := by
    have pos := sp.slot k (by unfold Slot at valid; omega)
    unfold Space at sp
    unfold Slot at valid
    exact (d.load _ _ (by omega) (by unfold Writing Scratch; intros; omega)).trans v
  exact ⟨same 10 (by decide) _ a.record,same 11 (by decide) _ a.index,same 12 (by decide) _ a.base⟩

theorem Batch.move (b : Batch m state items body) (d : Delta m m' (Writing s))
    (sp : Space s 320) (hist : HistoryBytes m' bs) : Batch m' state items bs := by
  unfold Space at sp
  exact ⟨b.seen.move d (by unfold Free Writing Scratch Below; intros; omega),
    b.pending.move d (by unfold Free Writing Scratch Below; intros; omega)
      (by unfold Free Writing Scratch Below; intros; omega),hist⟩

theorem copied (h : Work .send code s t pc) (old : HistoryBytes t.external body)
    (d : Delta t.external u.external (CopyWrites t (bump providerPtr body.length) xs.length))
    (data : Resident u.external (bump providerPtr body.length) xs)
    (fit : body.length + xs.length ≤ 0x400000) :
    Delta t.external u.external (Writing s) ∧
    memLoad u.external 0x100466730 32 = word32 body.length ∧
    Resident u.external providerPtr (body ++ xs) := by
  have p : (bump providerPtr body.length).toNat = 0x100466740 + body.length :=
    addr _ _ (by change 0x100466740 + _ < _; omega)
  have depth := h.room
  have pos : (stackPtr t).toNat = (stackPtr s).toNat - 120 := h.region
  unfold Space at depth
  have same := old.move d (by unfold Free CopyWrites Below Span; intros; omega)
  exact ⟨d.widen (by unfold Writing Scratch CopyWrites Below Span; intros; omega),
    same.count,same.data.append data⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
