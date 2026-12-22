import Harness.Proofs.ServiceHistoryDeliveryOutcome

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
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

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes} {items : List Item} {fresh : List Bytes}

variable {acc todo : List Item} {it : Item}

def Iteration (s : X86.State σ) (i k j : Nat) :=
  ((stackPtr s).toNat - 2304 ≤ j ∧ j < (stackPtr s).toNat - 88) ∨
  ((stackPtr s).toNat - 72 ≤ j ∧ j < (stackPtr s).toNat - 64) ∨
  ((stackPtr s).toNat - 52 ≤ j ∧ j < (stackPtr s).toNat - 48) ∨
  (0x1004666b0 + 16*i ≤ j ∧ j < 0x100466730) ∨
  (0x100866740 + 65*k ≤ j ∧ j < 0x1008a7744)

structure Stable (s : X86.State σ) (m : σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items : List Item) : Prop where
  proj : Projection m state.projection
  hist : HistoryBytes m state.provider
  data : Decode.FunctionData m raw pair
  bytes : Resident m batchPtr pair.1
  size : Cell s m 8 (word pair.1.length)
  src : Cell s m 10 Routine.receive.input
  len : Cell s m 11 (word raw.length)
  wire : pair.1 = serialize items
  valid : ValidBatch [] items

structure Link (m : σ) (i k : Nat) (it : Item) : Prop where
  index : i < 8
  kind : memLoad m (actionPtr i) 32 = word32 (tag it)
  id : ∀ a, it = .call a → ∃ j, j < k ∧ memLoad m (actionPtr i + 4) 32 = word32 j ∧
    Identity m j a.id

structure RecordAt (m : σ) (i k : Nat) (it : Item) : Prop extends Link m i k it where
  size : memLoad m (actionPtr i + 12) 32 = word32 (payload it).length
  bytes : ∃ n, memLoad m (actionPtr i + 8) 32 = word32 n ∧
    n + (payload it).length ≤ 0x100000 ∧ Resident m (bump batchPtr n) (payload it)

def PrefixAt (m : σ) (acc : List Item) (k : Nat) :=
  ∀ i, ∀ hi : i < acc.length, RecordAt m i k acc[i]

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem RecordAt.action (h : RecordAt m i k it) : Action m i it := by
  refine ⟨h.index,h.kind,?_,h.size,h.bytes⟩
  intro c eq
  obtain ⟨idx,_,v,id⟩ := h.id c eq
  exact ⟨idx,v,id⟩

end

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Stable.limit (h : Stable s m state raw pair items) : pair.1.length ≤ 0x100000 :=
  h.wire.symm ▸ h.valid.2.2.2.2

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Stable.nonempty (h : Stable s m state raw pair items) : pair.1 ≠ [] := by
  rw [h.wire,serialize]; simp

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Stable.count (h : Stable s m state raw pair items) :
    memLoad m batchPtr 8 = BitVec.ofNat 8 items.length := by
  have bs := h.bytes
  rw [h.wire,serialize] at bs
  have val := resident8 bs 0 (by simp)
  rw [bump_zero] at val
  exact val

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Stable.complete (h : Stable s m state raw pair items) (seen : Seen m fresh)
    (records : PrefixAt m items fresh.length) : Complete s m state raw pair items fresh := by
  refine ⟨⟨?_,h.proj,seen,⟨h.count,h.valid.1.2,fun j ok => (records j ok).action⟩,
    h.bytes,h.limit,h.nonempty⟩,h.hist,h.size,h.src,h.data⟩
  intro calls
  have nonempty : commands items ≠ [] := fun e => calls (by rw [e]; rfl)
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨it,hi,hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp hi
  have call : it = .call c := by cases it <;> simp [Item.asCall] at hc ⊢; exact hc
  obtain ⟨j,hj,_⟩ := (records i lt).id c (eq.trans call)
  exact Nat.zero_lt_of_lt hj

theorem Link.move (h : Link m i k it) (d : Delta m m' P)
    (entry : Free P (actionPtr i).toNat ((actionPtr i).toNat + 8))
    (names : Free P 0x100866740 (0x100866740 + 65*k)) (more : k ≤ n) : Link m' i n it := by
  have pos := actionAddr i h.index
  have ip := h.index
  have p4 : (actionPtr i + 4).toNat = (actionPtr i).toNat + 4 := addr _ 4 (by omega)
  refine ⟨h.index,(d.load _ _ (by omega)
    (entry.part (Nat.le_refl _) (by omega))).trans h.kind,?_⟩
  intro a eq
  obtain ⟨j,lt,v,id⟩ := h.id a eq
  have ptr := idAddr j id.index
  exact ⟨j,by omega,(d.load _ _ (by omega) (entry.part (by omega) (by omega))).trans v,
    id.move d (names.part (by omega) (by omega))⟩

theorem PrefixAt.move (h : PrefixAt m acc k) (d : Delta m m' (Iteration s acc.length k))
    (sp : Space s 2304) (more : k ≤ n) (small : k ≤ 4096) : PrefixAt m' acc n := by
  unfold Space at sp
  intro i hi
  have recd := h i hi
  have ip := recd.index
  have pos := actionAddr i ip
  have p8 : (actionPtr i + 8).toNat = (actionPtr i).toNat + 8 := addr _ 8 (by omega)
  have p12 : (actionPtr i + 12).toNat = (actionPtr i).toNat + 12 := addr _ 12 (by omega)
  refine ⟨recd.toLink.move d (by unfold Free Iteration; intros; omega)
    (by unfold Free Iteration; intros; omega) more,
    (d.load _ _ (by omega) (by unfold Iteration; intros; omega)).trans recd.size,?_⟩
  obtain ⟨j,v,lim,data⟩ := recd.bytes
  have b : (bump batchPtr j).toNat = 0x1003666b0 + j :=
    addr _ _ (by change 0x1003666b0 + j < 2^64; omega)
  exact ⟨j,(d.load _ _ (by omega) (by unfold Iteration; intros; omega)).trans v,lim,
    d.bytes data (by omega) (by unfold Iteration; intros; omega)⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem PrefixAt.extend (h : PrefixAt m acc k) (next : RecordAt m acc.length k it) :
    PrefixAt m (acc ++ [it]) k := by
  intro i hi
  by_cases lt : i < acc.length
  · rw [List.getElem_append_left lt]; exact h i lt
  rw [List.length_append,List.length_singleton] at hi
  obtain rfl : i = acc.length := by omega
  simpa using next

theorem Stable.move [Separate σ] (h : Stable s m state raw pair items)
    (d : Delta m m' (Iteration s i k)) (sp : Space s 2304) :
    Stable s m' state raw pair items := by
  have depthOK := sp
  unfold Space at depthOK
  have limit := h.hist.small
  have bound := h.limit
  have pos : batchPtr.toNat = 0x1003666b0 := rfl
  exact ⟨h.proj.move d (by unfold Free Iteration; intros; omega),
    h.hist.move d (by unfold Free Iteration; intros; omega),
    h.data.transport (toDecoder d (by unfold Iteration; intros; omega))
      (by unfold Iteration; intros; omega),
    d.bytes h.bytes (by omega) (by unfold Iteration; intros; omega),
    h.size.move d sp (by unfold Free Iteration; intros; omega),
    h.src.move d sp (by unfold Free Iteration; intros; omega),
    h.len.move d sp (by unfold Free Iteration; intros; omega),h.wire,h.valid⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
