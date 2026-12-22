import Harness.Proofs.HighResponseCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertStep CertWalk SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m : σ} {i j pc : Nat} {x : Word} {bs xs : Bytes}

structure Emitting (s t : X86.State σ) (m : σ) (pc : Nat) (bs : Bytes) (ix : Word) : Prop
    extends toChecked : InReply s t pc bs.length where
  diff : Changed m t.external (EmitWrites s bs.length)
  saved : memLoad t.external (frameAt s 48) 64 = ix
  table : gpr t 12 = values
  bytes : Resident t.external batchBase bs

variable {ix : Word} {b : UInt8}

theorem Emitting.plain (p : Emitting s t m pc bs ix) : Decode.Emitting s t m pc bs ix :=
  ⟨p.toChecked.toInReply,p.diff,p.saved,p.table,p.bytes⟩

theorem Emitting.certify (p : Decode.Emitting s t m pc bs ix)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) : Emitting s t m pc bs ix :=
  ⟨⟨p.toInReply,safe,walk⟩,p.diff,p.saved,p.table,p.bytes⟩

theorem Emitting.later (p : Emitting s t m i bs ix) (q : CertCursor emitCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3)
    (base : gpr u 12 = gpr t 12) : Emitting s u m j bs ix :=
  Emitting.certify (p.plain.later q.toCursor bp sp len base) p.safe (p.cert.join q.cert)

variable [Separate σ] {l : Nat}

theorem Emitting.write (p : Emitting s t m i bs ix) (fit : bs.length < 1048576)
    {v : BitVec 8} (w : PutBlock t u j x v) (eq : x = outPtr bs) (val : v = b.toBitVec) :
    Emitting s u m j (bs ++ [b]) ix :=
  Emitting.certify (p.plain.write fit w.toPutBlock eq val) p.safe (p.cert.join (.one w.cert))

theorem Emitting.save (p : Emitting s t m i bs ix)
    (w : PutBlock t u j (gpr t 5 + (-48#64)) x) : Emitting s u m j bs x :=
  Emitting.certify (p.plain.save w.toPutBlock) p.safe (p.cert.join (.one w.cert))

theorem Emitting.copy [StackModel σ] (p : Emitting s t m pc bs ix) (ref : Reference m i l xs)
    (push : Pushed t u 0x1f (pcAt j)) (target : (pcAt j).toNat < memoryLimit σ)
    (dst : gpr t 7 = outPtr bs) (src : gpr t 6 = bump decoded l)
    (len : gpr t 2 = BitVec.ofNat 64 xs.length) (fit : bs.length + xs.length ≤ 1048576)
    (call : CertStep t u) (safe : SafeReturn (pcAt j) := by decide) :
    ∃ v, Emitting s v m j (bs ++ xs) ix ∧ ∀ r ∈ preserved, gpr v r = gpr t r := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 48 (by decide)
  have := ref.fits
  have := out_nat p.size
  have dd : decoded.toNat = 0x1009e7770 := rfl
  have bb : batchBase.toNat = 0x1003666b0 := rfl
  have source := bump_nat decoded l (by omega)
  have ext := p.toChecked.extend (nextSize := (bs ++ xs).length)
    (by rw [List.length_append]; omega) (by rw [List.length_append]; exact fit)
  have input := p.diff.bytes ref.bytes (by omega)
    (by unfold EmitWrites CopyChanges SpanAt; intros; omega)
  obtain ⟨v,q,ch,written,keep⟩ := ext.memcpy push target dst src len
    (.inl (by rw [List.length_append]; omega)) input (.inr (by omega)) (by omega) call safe
  refine ⟨v,⟨q,?_,?_,(keep 12 (by decide)).trans p.table,?_⟩,keep⟩
  · rw [List.length_append]
    exact (p.diff.widen (by unfold EmitWrites CopyChanges SpanAt; intros; omega)).trans
      (ch.widen (by unfold EmitWrites CopyChanges SpanAt; intros; omega))
  · rw [ch.load _ _ (by omega) (by unfold CopyChanges SpanAt; intros; omega),p.saved]
  · exact (ch.bytes p.bytes (by omega) (by unfold CopyChanges SpanAt; intros; omega)).append written

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
