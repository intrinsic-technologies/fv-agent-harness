import Harness.Proofs.ServiceDecodeCallee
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
variable {num size tag id data : Nat}

structure StringRow (m : σ) (i : Nat) (xs : Bytes) : Prop where
  small : i ≤ 65536
  source : ∃ l, l < 4194304 ∧ field32 m (cell i 12) l ∧ CText m (bump decoded l) xs

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem StringRow.bound (h : StringRow m i xs) : xs.length < 4194304 := by
  obtain ⟨_,_,_,src⟩ := h.source
  have := src.lo
  have := src.hi
  omega

theorem StringRow.transport (h : StringRow m i xs) (d : Changed m m' P)
    (off : ∀ j, 0x1008a7750 ≤ j → j < 0x100de7770 → ¬ P j) : StringRow m' i xs := by
  obtain ⟨l,hl,cell,src⟩ := h.source
  have := src.lo
  have := src.hi
  exact ⟨h.small,l,hl,d.table (fun j lo hi => off j lo (by omega)) h.small (by decide) cell,
    src.lo,src.hi,src.clean,d.bytes src.bytes (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by
      simp only [List.length_append,List.length_cons,List.length_nil]
      intro k lo hi; exact off k (by omega) (by omega))⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem StringRow.reference (h : StringRow m i xs) : ∃ l, Reference m i l xs := by
  obtain ⟨l,hl,cell,src⟩ := h.source
  have dd : decoded.toNat = 0x1009e7770 := rfl
  have := bump_nat decoded l (by omega)
  have := src.hi
  refine ⟨l,h.small,cell,by omega,?_⟩
  have b := src.bytes.take xs.length
  rw [List.take_left] at b
  exact b

def added (id : Nat) (xs ys : Bytes) := (if id = 0 then 0 else xs.length+1) + ys.length + 5

structure AddArgs (s ancestor : X86.State σ) (num size tag id data : Nat) (xs ys : Bytes) : Prop
    extends CalleeArgs s where
  parent : ReplyArgs ancestor
  loc : gpr s 7 = frameAt ancestor 480
  above : (stackPtr s).toNat + 8 ≤ (frameAt ancestor 480).toNat
  numField : field32 s.external (frameAt ancestor 480) num
  sizeField : field32 s.external (frameAt ancestor 476) size
  count : num ≤ 8
  size : size ≤ 1048576
  argTag : dword s 6 = BitVec.ofNat 32 tag
  argId : dword s 2 = BitVec.ofNat 32 id
  argData : dword s 1 = BitVec.ofNat 32 data
  name : if id = 0 then xs = [] else StringRow s.external id xs
  payload : StringRow s.external data ys

def AddWrites (ancestor : X86.State σ) (num j : Nat) :=
  SpanAt (frameAt ancestor 480) 8 j ∨ SpanAt (recordAt ancestor num 0) 20 j

structure Added (ancestor : X86.State σ) (m : σ)
    (num size tag id data : Nat) (xs ys : Bytes) : Prop where
  numField : field32 m (frameAt ancestor 480) (num+1)
  sizeField : field32 m (frameAt ancestor 476) (size + added id xs ys)
  tagField : field32 m (recordAt ancestor num 0) tag
  idField : field32 m (recordAt ancestor num 4) id
  dataField : field32 m (recordAt ancestor num 8) data
  idLen : field32 m (recordAt ancestor num 12) xs.length
  dataLen : field32 m (recordAt ancestor num 16) ys.length

variable (h : AddArgs s ancestor num size tag id data xs ys)
include h

theorem AddArgs.idBound : id ≤ 65536 ∧ xs.length < 4194304 := by
  have name := h.name
  split at name
  · rw [name,List.length_nil]; omega
  · exact ⟨name.small,name.bound⟩

theorem AddArgs.addedBound : added id xs ys < 2^32 := by
  have := h.idBound
  have := h.payload.bound
  unfold added
  split <;> omega

theorem AddArgs.aboveBatch (j : Nat) (row : num < 8) (w : AddWrites ancestor num j) :
    (stackPtr s).toNat + 8 ≤ j ∧ j < (stackPtr ancestor).toNat - 320 := by
  have := h.parent.recordNat row (k := 0) (by decide)
  have := h.parent.localNat 480 (by decide)
  have := h.parent.depth
  have := h.above
  unfold AddWrites SpanAt at w
  omega

variable [Separate σ]

theorem AddArgs.tempString (p : Callee s t pc Nowhere) (str : StringRow s.external i bs) :
    StringRow t.external i bs := by
  have := h.room.1
  exact str.transport p.total (by simp only [Spills,Nowhere,or_false]; intros; omega)

theorem AddArgs.countNow (p : Callee s t pc Nowhere) :
    memLoad t.external (frameAt ancestor 480) 32 = BitVec.ofNat 32 num := by
  have := h.above
  have := h.parent.localNat 480 (by decide)
  have := h.parent.room.2
  exact (p.total.load _ _ (by omega) (by simp only [Spills,Nowhere,or_false]; intros; omega)).trans h.numField

theorem AddArgs.sizeNow (p : Callee s t pc Nowhere) :
    memLoad t.external (frameAt ancestor 476) 32 = BitVec.ofNat 32 size := by
  have := h.above
  have := h.parent.localNat 480 (by decide)
  have := h.parent.localNat 476 (by decide)
  have := h.parent.room.2
  exact (p.total.load _ _ (by omega) (by simp only [Spills,Nowhere,or_false]; intros; omega)).trans h.sizeField

end JobChannel.HTTPS.Agent.ServiceElf.Decode
