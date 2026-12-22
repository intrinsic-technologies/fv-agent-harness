import Harness.Proofs.ServiceDecodeBind
import Harness.Proofs.ServiceDecodeEmitOps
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

def recordAt (s : X86.State σ) (i k : Nat) :=
  slotSP s 1 + (rowIndex i <<< (2 : Nat)) + (-BitVec.ofNat 64 (472-k))

def outPtr (bs : Bytes) := bump batchBase bs.length

def EmitWrites (s : X86.State σ) (n j : Nat) :=
  ((stackPtr s).toNat ≤ j+56 ∧ j+48 < (stackPtr s).toNat) ∨
  CopyChanges s batchBase n j

structure Emitting (s t : X86.State σ) (m : σ) (pc : Nat) (bs : Bytes) (ix : Word) : Prop
    extends InReply s t pc bs.length where
  diff : Changed m t.external (EmitWrites s bs.length)
  saved : memLoad t.external (frameAt s 48) 64 = ix
  table : gpr t 12 = values
  bytes : Resident t.external batchBase bs

variable {ix : Word} {b : UInt8} {n : Nat}

theorem ReplyArgs.recordNat (args : ReplyArgs s) (small : i < 8) (field : k ≤ 16) :
    (recordAt s i k).toNat = (stackPtr s).toNat - 480 + 20*i + k := by
  have := args.depth
  have := args.room.2
  have := args.room.sp 1 (by decide)
  simp only [recordAt,rowIndex,← BitVec.sub_eq_add_neg,BitVec.toNat_sub,BitVec.toNat_add,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem Emitting.later (p : Emitting s t m i bs ix) (q : Cursor emitCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3)
    (base : gpr u 12 = gpr t 12) : Emitting s u m j bs ix :=
  ⟨p.toInReply.later q bp sp len,q.mem.symm ▸ p.diff,q.mem.symm ▸ p.saved,base.trans p.table,
    q.mem.symm ▸ p.bytes⟩

omit [Bindings] in
theorem out_nat (size : bs.length ≤ 1048576) : (outPtr bs).toNat = 0x1003666b0 + bs.length := by
  have b : batchBase.toNat = 0x1003666b0 := rfl
  rw [outPtr,bump_nat _ _ (by omega),b]

omit [Bindings] in
theorem out_append : outPtr (bs ++ xs) = bump (outPtr bs) xs.length := by
  rw [outPtr,List.length_append,bump_add]; rfl

omit [Bindings] in
theorem out_byte : outPtr (bs ++ [b]) = outPtr bs + 1 := by rw [out_append]; rfl

theorem Emitting.field (p : Emitting s t m pc bs ix)
    (lo : (stackPtr s).toNat ≤ x.toNat+488) (hi : x.toNat + n/8 + 56 ≤ (stackPtr s).toNat) :
    memLoad t.external x n = memLoad m x n := by
  have := p.args.depth
  have := p.args.room.2
  have := p.size
  have b : batchBase.toNat = 0x1003666b0 := rfl
  exact p.diff.load _ _ (by omega) (by unfold EmitWrites CopyChanges SpanAt; intros; omega)

theorem Emitting.record (p : Emitting s t m pc bs ix) (small : i < 8) (field : k ≤ 16)
    (width : n ≤ 32) :
    memLoad t.external (recordAt s i k) n = memLoad m (recordAt s i k) n := by
  have := p.args.recordNat small field
  have := p.args.depth
  apply p.field <;> omega

theorem Emitting.row (p : Emitting s t m pc bs ix) (small : i ≤ 65536)
    (h : field32 m (cell i 12) j) :
    memLoad t.external (cell i 12) 32 = BitVec.ofNat 32 j := by
  have := p.args.depth
  have := p.size
  have b : batchBase.toNat = 0x1003666b0 := rfl
  exact p.diff.table (by unfold EmitWrites CopyChanges SpanAt; intros; omega) small (by decide) h

theorem Emitting.selected (p : Emitting s t m pc bs ix)
    (h : Selected s m raw a stop chunks n) :
    Selected s t.external raw a stop chunks n := by
  have := p.args.depth
  have := p.size
  have b : batchBase.toNat = 0x1003666b0 := rfl
  exact h.transport p.args p.diff (by unfold EmitWrites CopyChanges SpanAt; intros; omega)
    (by unfold EmitWrites CopyChanges SpanAt; intros; omega)

variable [Separate σ]

theorem Emitting.rd (p : Emitting s t m pc bs ix) (small : i < 8) (field : k ≤ 16)
    (width : n ≤ 4) (eq : x = recordAt s i k) : DataReadable t x n := by
  have := p.args.recordNat small field
  have := p.args.depth
  have := p.args.room.2
  rw [eq]
  exact p.loaded.read (.inr (.inl (by omega)))

theorem Emitting.wr (p : Emitting s t m pc bs ix) (fit : bs.length < 1048576)
    (eq : x = outPtr bs) : DataWritable t x 1 := by
  rw [eq]
  have := out_nat p.size
  exact p.loaded.write (.inr (.inr (.inr (.inl (by omega)))))

theorem Emitting.write (p : Emitting s t m i bs ix) (fit : bs.length < 1048576)
    {v : BitVec 8} (w : PutBlock t u j x v) (eq : x = outPtr bs) (val : v = b.toBitVec) :
    Emitting s u m j (bs ++ [b]) ix := by
  subst x v
  have := out_nat p.size
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 48 (by decide)
  have bb : batchBase.toNat = 0x1003666b0 := rfl
  have len : (bs ++ [b]).length = bs.length+1 := by rw [List.length_append]; rfl
  have ext := p.toInReply.extend (nextSize := (bs ++ [b]).length) (by omega) (by omega)
  have ch : Changed t.external u.external (SpanAt (outPtr bs) 1) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  refine ⟨ext.put w (by omega) (by unfold SpanAt ReplyLocal; intros; omega),?_,?_,?_,?_⟩
  · exact (p.diff.widen (by unfold EmitWrites CopyChanges SpanAt; intros; omega)).trans
      (ch.widen (by unfold EmitWrites CopyChanges SpanAt; intros; omega))
  · rw [ch.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.saved]
  · rw [w.regs,p.table]
  · apply (ch.bytes p.bytes (by omega) (by unfold SpanAt; intros; omega)).append
    rw [w.mem]
    exact p.loaded.put (a := t) (outPtr bs) _ (.inr (.inr (.inr (.inl (by omega)))))

end JobChannel.HTTPS.Agent.ServiceElf.Decode
