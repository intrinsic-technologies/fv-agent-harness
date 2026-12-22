import Harness.Proofs.ServiceDecodeQuoteState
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
open _root_.JobChannel.Harness.Tools
open ToolsArgs (hex4 HexResult escapeByte encodeScalar stringLoop)
variable {b z : UInt8} {out tail left : Bytes} {fuel : Nat} {y : Word}

theorem QuoteArgs.posArea (h : QuoteArgs s) : Area (gpr s 7+8) 8 := by
  have := h.pos
  have := h.cur
  have := h.hi
  have := h.room.1
  exact .inr (.inl (by omega))

theorem QuoteArgs.endArea (h : QuoteArgs s) : Area (gpr s 7+16) 8 := by
  have := h.endPos
  have := h.cur
  have := h.hi
  have := h.room.1
  exact .inr (.inl (by omega))

theorem QuoteArgs.unitArea (h : QuoteArgs s) : Area (unitSlot s) 4 := by
  have := h.unit
  obtain ⟨lo,hi⟩ := h.room
  exact .inr (.inl (by omega))

theorem QuoteAt.outputArea (p : QuoteAt s t pc i k xs out) (space : i+1+out.length < k) :
    Area (emitAt i out) 1 := by
  have := p.limit
  have := tokenAt_nat (i := i) (by omega)
  refine .inr (.inr (.inl ?_))
  rw [emitAt,bump_nat _ _ (by omega)]
  omega

variable [Separate σ]

theorem QuoteAt.byte (p : QuoteAt s t pc i k (b::xs) out) :
    DataReadable t (rawAt k) 1 ∧ memLoad t.external (rawAt k) 8 = b.toBitVec := by
  have := p.limit
  rw [List.length_cons] at this
  have := rawAt_nat (i := k) (by omega)
  refine ⟨p.loaded.read (.inl (by omega)),?_⟩
  have u := resident8 p.source 0 (by simp)
  rw [bump_zero] at u; exact u

theorem QuoteAt.consume (p : QuoteAt s t pc i k (b::xs) out)
    (w : PutBlock t u j (gpr s 7+8) (rawAt (k+1))) :
    QuoteAt s u j i (k+1) xs out ∧
      DataReadable u (rawAt k) 1 ∧ memLoad u.external (rawAt k) 8 = b.toBitVec := by
  have := p.fit
  have lim := p.limit
  rw [List.length_cons] at lim
  have := p.info.room.1
  have := p.info.pos
  have := p.info.cur
  have := p.info.hi
  have := p.info.offset
  have := p.info.endPos
  have := tokenAt_nat (i := i) (by omega)
  have := rawAt_nat (i := k) (by omega)
  have wider : Callee s t pc (QuoteWrites s i (k+1)) :=
    p.toCallee.widen (by unfold QuoteWrites SpanAt; intros; omega)
  obtain ⟨q,d,pos⟩ := wider.store w p.info.posArea
    (fun _ h => .inr (.inl h)) (by decide) (by decide)
  have raw := d.bytes p.source (by rw [List.length_cons]; omega)
    (by unfold SpanAt; rw [List.length_cons]; intros; omega)
  refine ⟨⟨q,p.info,by omega,by omega,?_,pos,?_,?_,?_⟩,
    q.loaded.read (.inl (by omega)),?_⟩
  · rw [rawAt,bump_add]
    exact Resident.tail (d := [b]) raw
  · rw [d.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.last,
      List.length_cons,show k+(xs.length+1) = k+1+xs.length by omega]
  · rw [field32,d.load _ _ (by omega) (by unfold SpanAt; intros; omega)]
    exact p.offset
  · exact d.bytes p.bytes (by omega) (by unfold SpanAt; intros; omega)
  · have u := resident8 raw 0 (by simp)
    rw [bump_zero] at u; exact u

theorem QuoteAt.emit (p : QuoteAt s t pc i k xs out) (space : i+1+out.length < k)
    (w : PutBlock t u j (emitAt i out) b.toBitVec) : QuoteAt s u j i k xs (out ++ [b]) := by
  have := p.limit
  have := p.info.room.1
  have := p.info.pos
  have := p.info.cur
  have := p.info.hi
  have := p.info.offset
  have := p.info.endPos
  have := tokenAt_nat (i := i) (by omega)
  have := rawAt_nat (i := k) (by omega)
  have addr : (emitAt i out).toNat = (tokenAt i).toNat + out.length :=
    bump_nat _ _ (by omega)
  obtain ⟨q,d,_⟩ := p.store w (p.outputArea space)
    (by intro x h; right; right; right; unfold SpanAt at h; omega) (by decide) (by decide)
  refine ⟨q,p.info,by simp only [List.length_append,List.length_cons,List.length_nil]; omega,p.limit,
    d.bytes p.source (by omega) (by unfold SpanAt; intros; omega),?_,?_,?_,?_⟩
  · rw [d.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.here]
  · rw [d.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.last]
  · rw [field32,d.load _ _ (by omega) (by unfold SpanAt; intros; omega)]
    exact p.offset
  · rw [w.mem]
    exact p.loaded.snoc (a := t) p.bytes (.inr (.inr (.inl (by omega)))) (by omega)

theorem QuoteAt.localWord {value : BitVec 32} (p : QuoteAt s t pc i k xs out)
    (w : PutBlock t u j (unitSlot s) value) :
    QuoteAt s u j i k xs out ∧ memLoad u.external (unitSlot s) 32 = value := by
  have := p.fit
  have := p.limit
  have := p.info.room.1
  have := p.info.pos
  have := p.info.cur
  have := p.info.hi
  have := p.info.offset
  have := p.info.endPos
  have := p.info.unit
  have := tokenAt_nat (i := i) (by omega)
  have := rawAt_nat (i := k) (by omega)
  obtain ⟨q,d,val⟩ := p.store w p.info.unitArea
    (by intro x h; left; unfold SpanAt at h; omega) (by decide) (by decide)
  refine ⟨⟨q,p.info,p.fit,p.limit,d.bytes p.source (by omega) (by unfold SpanAt; intros; omega),
    ?_,?_,?_,d.bytes p.bytes (by omega) (by unfold SpanAt; intros; omega)⟩,val⟩
  · rw [d.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.here]
  · rw [d.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.last]
  · rw [field32,d.load _ _ (by omega) (by unfold SpanAt; intros; omega)]
    exact p.offset

end JobChannel.HTTPS.Agent.ServiceElf.Decode
