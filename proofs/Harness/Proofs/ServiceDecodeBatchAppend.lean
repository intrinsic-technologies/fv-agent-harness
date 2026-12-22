import Harness.Proofs.ServiceDecodeBatch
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

variable {items : List Item} {item : Item} {num : Nat}

variable {id tag data : Nat}

theorem ReplyArgs.addArea (a : ReplyArgs ancestor) (row : num < 8)
    (w : AddWrites ancestor num j) : BatchArea ancestor j := by
  have := a.recordNat row (k := 0) (by decide)
  have := a.localNat 480 (by decide)
  have := a.depth
  unfold BatchArea
  unfold AddWrites SpanAt at w
  omega

theorem Batch.append (h : Batch ancestor s.external items)
    (args : AddArgs s ancestor items.length (serialize items).length tag id data xs ys)
    (r : AddSuccess s t ancestor items.length (serialize items).length tag id data xs ys)
    (entry : Staged ancestor t.external items.length item)
    (total : field32 t.external (frameAt ancestor 476) ((serialize items).length + item.encode.length))
    (amount : added id xs ys = item.encode.length) :
    Batch ancestor t.external (items ++ [item]) := by
  have := r.row
  have := args.parent.depth
  have := args.parent.localNat 480 (by decide)
  have := args.parent.recordNat r.row (k := 0) (by decide)
  have := args.above
  have := args.room.1
  have old : Records ancestor t.external 0 items := by
    refine h.records.move args.parent r.delta ?_ (num := items.length) ?_ (by omega) h.row
    · unfold TableAway Spills AddWrites SpanAt
      intros; omega
    · unfold RecordsAway Spills AddWrites SpanAt
      intros; omega
  refine ⟨?_,?_,?_,?_,old.appendOne (by rw [Nat.zero_add]; exact entry)⟩
  · rw [List.length_append,List.length_singleton]; omega
  · rw [batchLength,← amount]; exact r.cap
  · rw [List.length_append,List.length_singleton]; exact r.fields.numField
  · rw [batchLength]; exact total

theorem Batch.message (h : Batch ancestor s.external items)
    (args : AddArgs s ancestor items.length (serialize items).length 7 0 data [] ys)
    (r : AddSuccess s t ancestor items.length (serialize items).length 7 0 data [] ys) :
    Batch ancestor t.external (items ++ [.message ys]) :=
  h.append args r r.message.1 r.message.2 (by simp [added,Item.encode,Frame.bytes,Frame.header,le32])

theorem Batch.call {cmd : Call} (h : Batch ancestor s.external items)
    (args : AddArgs s ancestor items.length (serialize items).length cmd.tool.tag.toNat id data cmd.id cmd.args)
    (r : AddSuccess s t ancestor items.length (serialize items).length cmd.tool.tag.toNat id data cmd.id cmd.args)
    (present : id ≠ 0) : Batch ancestor t.external (items ++ [.call cmd]) :=
  h.append args r (r.call present).1 (r.call present).2
    (by simp [added,present,Item.encode,le32]; omega)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
