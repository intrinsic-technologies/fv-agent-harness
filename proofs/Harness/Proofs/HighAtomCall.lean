import Harness.Proofs.HighAtomCallSpec
import Harness.Proofs.ProcessService.HighQuoteSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Doc

theorem quoteCall (qrun : HighQuote) : HighQuoteCall := by
  intro σ _ _ _ _ _ _ _ _ s t u pc ret j n x xs
  intro p w cur dst area base here last src len bound valid safe walk
  have f96 := p.args.localNat 96 (by decide)
  have f88 := p.args.localNat 88 (by decide)
  have f80 := p.args.localNat 80 (by decide)
  have f224 := p.args.localNat 224 (by decide)
  have := p.args.depth
  have := p.args.room.2
  have := p.spNat
  have := w.spNat
  have addr := rawAt_nat (i := j) (by omega)
  have ptr := (w.keep 7 (by decide)).trans cur
  have out := (w.keep 6 (by decide)).trans dst
  have off : (0x1008a7764 ≤ x.toNat ∧ x.toNat+4 ≤ 0x1009e7770) ∨
      ((stackPtr u).toNat+8 ≤ x.toNat ∧ x.toNat+4 ≤ (frameAt s 96).toNat) := by
    rcases area with rfl | h
    · right; omega
    · exact .inl h
  have qa : QuoteArgs u := ⟨w.args,by rw [ptr]; omega,by rw [ptr]; omega,
    by rw [ptr,out]; omega⟩
  have input : QuoteInput u j xs := by
    refine ⟨qa,by omega,?_,?_,?_,?_⟩
    · rw [ptr,w.diff.load _ _ (by omega) (by unfold Spills; intros; omega),base]
    · rw [ptr,curEight,w.diff.load _ _ (by omega) (by unfold Spills; intros; omega)]
      exact here
    · rw [ptr,curEnd,w.diff.load _ _ (by omega) (by unfold Spills; intros; omega),last,len]
    · exact w.diff.bytes src (by omega) (by unfold Spills; intros; omega)
  have top : stackTop u = pcAt ret := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨v,k,lo,hi,back,d,cert,ok⟩ :=
    qrun (fuel := n) (w.site quotedFound) input (by omega) (by rw [top]; exact safe)
  rw [len] at hi ok
  have ch : Changed t.external v.external (QuotedWrites s t x j k) := by
    refine Changed.trans (w.diff.widen (fun a h => .inl (by unfold Spills at *; omega))) ?_
    apply d.widen
    unfold QuoteWrites
    rw [ptr,curEight,out]
    unfold QuotedWrites Moved pos Spills
    intro a mem; rcases mem with spill | other
    · left; omega
    · exact .inr other
  have aft := w.back back
  have inside : ∀ a, QuotedWrites s t x j k a → ReplyLocal s 0 a := by
    unfold QuoteArea at area
    unfold QuotedWrites Spills Moved pos SpanAt ReplyLocal
    intros; rcases area with rfl|h <;> omega
  refine ⟨v,k,⟨p.after aft ch inside,lo,hi,aft,ch,?_⟩,walk.join cert⟩
  intro bs rest eq
  obtain ⟨space,slot,bytes,now,tail⟩ := ok _ _ eq
  rw [out] at slot
  rw [ptr,curEight] at now
  have clean : 0 ∉ bs := by
    cases xs with
    | nil => rw [quoteResult] at eq; cases eq
    | cons c cs =>
      by_cases quote : c = 34
      · subst c
        rw [quotedString (by rw [List.length_cons] at len; omega)] at eq
        exact (Controller.UTF8.units (ToolsArgs.string_utf8 valid eq).1).encode.1
      · simp [quoteResult,quote] at eq
  have := tokenAt_nat (i := j) (by omega)
  exact ⟨space,slot,⟨by omega,by omega,clean,bytes⟩,now,tail⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
