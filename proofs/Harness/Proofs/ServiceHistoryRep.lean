import Harness.Proofs.ServiceHistoryFinished
import Harness.Proofs.ServiceHistoryParser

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

open _root_.JobChannel.Harness

def projectPtr : Word := 0x1001666a0
def batchPtr : Word := 0x1003666b0
def providerPtr : Word := 0x100466740
def idPtr (i : Nat) : Word := bump 0x100866740 (65*i)
def actionPtr (i : Nat) : Word := bump 0x1004666b0 (16*i)
def tablePtr (t : Tool) : Word := bump 0x10002e040 (8*t.tag.toNat)

omit [Bindings] in
theorem idAddr (i : Nat) (small : i < 4096) :
    (idPtr i).toNat = 0x100866740 + 65*i :=
  addr _ _ (by change 0x100866740 + 65*i < 2^64; omega)

omit [Bindings] in
theorem actionAddr (i : Nat) (small : i < 8) :
    (actionPtr i).toNat = 0x1004666b0 + 16*i :=
  addr _ _ (by change 0x1004666b0 + 16*i < 2^64; omega)

omit [Bindings] in
theorem tableRange (t : Tool) :
    0x10002e040 ≤ (tablePtr t).toNat ∧ (tablePtr t).toNat + 8 ≤ 0x10002e078 := by
  cases t <;> decide

def Tools (m : σ) : Prop := ∀ t, memLoad m (tablePtr t) 64 = pcAt (nameOffset t)

structure Identity (m : σ) (i : Nat) (id : Bytes) : Prop where
  index : i < 4096
  size : id.length ≤ 64
  len : memLoad m (idPtr i) 8 = BitVec.ofNat 8 id.length
  data : Resident m (idPtr i + 1) id

structure Seen (m : σ) (ids : List Bytes) : Prop where
  count : memLoad m 0x1008a7740 32 = word32 ids.length
  small : ids.length ≤ 4096
  records : ∀ i, ∀ hi : i < ids.length, Identity m i ids[i]

def tag : Item → Nat
  | .call a => a.tool.tag.toNat
  | .message _ => 7

def payload : Item → Bytes
  | .call a => a.args
  | .message b => b

structure Action (m : σ) (i : Nat) (item : Item) : Prop where
  index : i < 8
  kind : memLoad m (actionPtr i) 32 = word32 (tag item)
  id : ∀ a, item = .call a → ∃ k, memLoad m (actionPtr i + 4) 32 = word32 k ∧
    Identity m k a.id
  size : memLoad m (actionPtr i + 12) 32 = word32 (payload item).length
  bytes : ∃ n, memLoad m (actionPtr i + 8) 32 = word32 n ∧
    n + (payload item).length ≤ 0x100000 ∧ Resident m (bump batchPtr n) (payload item)

structure Pending (m : σ) (items : List Item) : Prop where
  count : memLoad m batchPtr 8 = BitVec.ofNat 8 items.length
  small : items.length ≤ 8
  records : ∀ i, ∀ hi : i < items.length, Action m i items[i]

structure Projection (m : σ) (bs : Bytes) : Prop where
  count : memLoad m 0x1003666a0 32 = word32 bs.length
  small : bs.length ≤ 0x200000
  data : Resident m projectPtr bs

structure HistoryBytes (m : σ) (bs : Bytes) : Prop where
  count : memLoad m 0x100466730 32 = word32 bs.length
  small : bs.length ≤ 0x400000
  data : Resident m providerPtr bs

structure Fields (m : σ) (h : History.State) : Prop where
  proj : Projection m h.projection
  hist : HistoryBytes m h.provider
  seen : Seen m h.seen
  pending : ∀ items, h.mode = .next items → Pending m items
  first : h.mode = .first → h.provider = []

structure Rep (m : σ) (h : History.State) : Prop where
  state : memLoad m statePtr 32 = h.mode.word
  fields : h.mode ≠ .stop → h.mode ≠ .done → Fields m h

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem initialRep
    (state : memLoad m statePtr 32 = 0)
    (proj : memLoad m 0x1003666a0 32 = 0) (used : memLoad m 0x100466730 32 = 0)
    (seen : memLoad m 0x1008a7740 32 = 0) : Rep m initial := by
  have empty (p : Word) : Resident m p [] := by intro i hi; cases hi
  refine ⟨state,fun _ _ => ⟨⟨proj,by decide,empty _⟩,
    ⟨used,by decide,empty _⟩,⟨seen,by decide,?_⟩,?_,fun _ => rfl⟩⟩
  · intro i hi; cases hi
  · intro items e; cases e

theorem stopped {h : History.State} (state : memLoad m statePtr 32 = 4) :
    Rep m (close h).1 := ⟨state,fun no => (no rfl).elim⟩

theorem Identity.buffer {id : Bytes} (r : Identity m i id) : Buffer m (idPtr i + 1) id := by
  have pos := idAddr i r.index
  have a : (idPtr i + 1).toNat = (idPtr i).toNat + 1 := addr _ 1 (by omega)
  exact ⟨.inl (.inl (by have := r.size; have := r.index; omega)),r.data⟩

theorem Projection.buffer (r : Projection m bs) : Buffer m projectPtr bs :=
  ⟨.inl (.inl (by change 0x100166694 ≤ 0x1001666a0 ∧ 0x1001666a0 + bs.length ≤ _
                  have := r.small; omega)),r.data⟩

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
