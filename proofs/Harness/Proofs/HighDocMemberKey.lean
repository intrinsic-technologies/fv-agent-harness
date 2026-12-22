import Harness.Proofs.HighDocMemberReadOps
import Harness.Proofs.HighDocReject
import Harness.Proofs.HighAtomCallSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Doc
open Doc.Member
open _root_.JobChannel.Harness.Tools (ws whitespace)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {n i j k parent idx fuel : Nat} {xs key tail rest name : Bytes}
    {names : List Bytes}

theorem saveKey (p : Doc.Member.Start s t n i j parent xs names) [Separate σ]
    (walk : CertWalk s t) :
    ∃ u, Doc.Member.Saved s t u n j parent xs ∧ CertWalk s u := by
  let h := Doc.Track.init p.toInReply (Doc.Member.Saves s)
  obtain ⟨a,wa⟩ := x31ef (h.site memberFound) (h.wr (h.address 56) (by decide) (by decide))
  obtain ⟨pa,sa⟩ := saveOne p.toInReply wa.toPutBlock (h.address 56) (by decide) (by decide)
  obtain ⟨b,wb⟩ := x31f3 (pa.site memberFound) (pa.wr (pa.address 120) (by decide) (by decide))
  obtain ⟨pb,sb⟩ := saveOne pa.toInReply wb.toPutBlock (pa.address 120) (by decide) (by decide)
  obtain ⟨c,wc⟩ := x31f7 (pb.site memberFound) (pb.wr (pb.address 104) (by decide) (by decide))
  obtain ⟨pc,sc⟩ := saveOne pb.toInReply wc.toPutBlock (pb.address 104) (by decide) (by decide)
  obtain ⟨u,wu⟩ := x31fb (pc.site memberFound) (pc.wr (pc.address 112) (by decide) (by decide))
  obtain ⟨pu,su⟩ := saveOne pc.toInReply wu.toPutBlock (pc.address 112) (by decide) (by decide)
  have regs : gpr u = gpr t := by rw [wu.regs,wc.regs,wb.regs,wa.regs]
  have := p.args.localNat 56 (by decide)
  have := p.args.localNat 120 (by decide)
  have := p.args.localNat 104 (by decide)
  have := p.args.localNat 112 (by decide)
  have := p.args.localNat 88 (by decide)
  have := p.args.depth
  have := p.args.room.2
  have d : Changed t.external u.external (Doc.Member.Saves s) :=
    (pa.diff.widen (fun _ e => .inl e)).trans
      ((pb.diff.widen (by unfold Doc.Member.Saves SpanAt; intros; omega)).trans
        ((pc.diff.widen (by unfold Doc.Member.Saves SpanAt; intros; omega)).trans
          (pu.diff.widen (by unfold Doc.Member.Saves SpanAt; intros; omega))))
  have track : Doc.Track s u t.external 0x31ff (Doc.Member.Saves s) := ⟨pu.toInReply,d⟩
  have toB := (walk.join (.one wa.cert)).join (.one wb.cert)
  have toU := (toB.join (.one wc.cert)).join (.one wu.cert)
  refine ⟨u,⟨track,p.regs.move (by intros; rw [regs]),
    p.cursor.keep p.args d (by unfold Moved pos Doc.Member.Saves SpanAt; intros; omega) regs,
    ⟨?_,?_,?_,?_⟩,?_,?_,by rw [regs]; exact p.top⟩,toU⟩
  · rw [untouched (k := 56) p.args pu.diff (by decide) (by decide) (by decide),
      untouched (k := 56) p.args pc.diff (by decide) (by decide) (by decide),
      untouched (k := 56) p.args pb.diff (by decide) (by decide) (by decide),sa,p.regs.model]
  · rw [untouched (k := 120) p.args pu.diff (by decide) (by decide) (by decide),
      untouched (k := 120) p.args pc.diff (by decide) (by decide) (by decide),sb,wa.regs,p.regs.out]
  · rw [untouched (k := 104) p.args pu.diff (by decide) (by decide) (by decide),sc,
      wb.regs,wa.regs,p.regs.len]
  · rw [su,wc.regs,wb.regs,wa.regs,p.regs.base]
  · have := p.args.localNat 96 (by decide)
    rw [track.slot 96 (by decide) (by decide) (by unfold Doc.Member.Saves SpanAt; intros; omega),p.fixed.base]
  · have := p.args.localNat 80 (by decide)
    rw [track.slot 80 (by decide) (by decide) (by unfold Doc.Member.Saves SpanAt; intros; omega),p.fixed.last]

theorem readKey [Separate σ] [StackModel σ] (exit : HighEpilogue) (quote : HighQuoteCall)
    (p : Doc.Member.Start s t n i j parent xs names) (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    match quoteResult n xs with
    | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
    | some (key,rest) => ∃ u, Doc.Member.DecodedKey s t u n i j parent key rest ∧ CertWalk s u := by
  obtain ⟨a,pa,wa⟩ := saveKey p walk
  obtain ⟨b,hb,gb⟩ := x31ff (CertCursor.start (pa.site memberFound))
  obtain ⟨c,hc,gc⟩ := x3203 hb
  obtain ⟨d,hd,gd⟩ := x320a hc
  have pd := pa.later hd.toCursor (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  obtain ⟨e,we,edge⟩ := x320d (pd.site memberFound) pd.pushRoom
  have call := pd.invoke p.constants we (by have := p.wide; change 0x100003212 < _; omega)
  have limit := p.cursor.fit
  rw [p.lenRaw] at limit
  obtain ⟨v,k,q,wv⟩ := quote (x := frameAt s 224) pd.toInReply call
    (by rw [gd,gc,gb,pa.bp]; rfl) (by
      have bp : gpr b 5 = gpr a 5 := by rw [gb]; rfl
      rw [gd,gc,bp,pa.bp]; rfl) (.inl rfl)
    (by rw [hd.mem]; exact pa.base) (by rw [hd.mem]; exact pa.cursor.ptr)
    (by rw [hd.mem]; exact pa.last) (by rw [hd.mem]; exact pa.cursor.src) p.lenRaw limit p.valid
    (by decide) ((wa.join hd.cert).join (.one edge))
  obtain ⟨f,hf,gf,ff⟩ := x3212 (CertCursor.start (q.site memberFound))
  obtain ⟨u,hu,gu⟩ := x3214 hf
  have pu := q.later hu.toCursor (by rw [gu,gf]) (by rw [gu,gf]) (by rw [gu,gf])
  rw [ff,dword,q.call.result] at pu
  cases ans : quoteResult n xs with
  | none =>
    rw [ans] at pu
    exact Checked.reject pu exit safe (wv.join hu.cert)
  | some pair =>
    obtain ⟨key,rest⟩ := pair
    rw [ans] at pu
    obtain ⟨lo,ptr,word,here,tail,len,src,space⟩ := q.success key rest ans
    have := p.args.depth
    have := p.args.localNat 56 (by decide)
    have := p.args.localNat 64 (by decide)
    have := p.args.localNat 120 (by decide)
    have := p.args.localNat 224 (by decide)
    have := p.args.localNat 88 (by decide)
    have := q.upper
    have := pd.spNat
    have changed : Changed t.external v.external (Doc.Member.Setup s j) :=
      (pd.diff.widen (by unfold Doc.Member.Saves Doc.Member.Setup SpanAt; intros; omega)).trans
        (q.changed.widen (by unfold Doc.Member.Setup QuotedWrites Spills Doc.Member.Spill Moved pos SpanAt; intros; omega))
    have slots : Doc.Member.Slots s v.external n := Doc.Member.Slots.keep (hd.mem.symm ▸ pa.model) p.args q.changed
      (by unfold Doc.Member.Saves QuotedWrites Spills Moved pos SpanAt; intros; omega)
    obtain ⟨row,last⟩ := stableRow p changed
    refine ⟨u,⟨⟨pu,by rw [hu.mem]; exact changed⟩,?_,?_,by rw [hu.mem]; exact ptr,
        k,tail,space,?_⟩,wv.join hu.cert⟩
    · rw [gu,gf,q.call.saved 13 (by decide),gd,gc,gb]; exact pa.regs.rows
    · rw [gu,gf,q.call.saved 12 (by decide),gd,gc,gb]; exact pa.top
    · rw [hu.mem]; exact ⟨lo,limit,len,slots,row,here,last,word,src⟩

theorem indexKey [Separate σ] (p : Doc.Member.DecodedKey s t u n i j parent key rest)
    (small : parent < 65536) (walk : CertWalk s u) :
    ∃ v, Doc.Member.Index s t v n i j (parent+1) key rest ∧ CertWalk s v := by
  obtain ⟨k,tail,space,data⟩ := p.data
  have := data.low
  have := data.len
  have := data.bound
  obtain ⟨a,ha,ga⟩ := x321a (CertCursor.start (p.site memberFound))
  obtain ⟨b,hb,gb⟩ := x321d ha
  have pb := p.later hb.toCursor (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,hc,gc⟩ := x3220 hb (pb.read 224 4 (by decide) (by decide))
  have addr : gpr b 5 + (-224#64) = frameAt s 224 := pb.address 224
  have off : gpr c 0 = BitVec.ofNat 64 (j+1) := by
    have ptr := p.ptr
    unfold field32 at ptr
    rw [gc,addr,hb.mem,ptr,u32_widen (by omega)]; rfl
  have pc := p.later hc.toCursor (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨v,wv⟩ := x3226 (pc.site memberFound) (pc.wr (pc.address 64) (by decide) (by decide))
  obtain ⟨pv,slot⟩ := saveOne pc.toInReply wv.toPutBlock (pc.address 64) (by decide) (by decide)
  have keep := pv.diff
  rw [hc.mem] at keep
  have changed : Changed t.external v.external (Doc.Member.Setup s j) :=
    p.diff.trans (keep.widen (by unfold Doc.Member.Setup SpanAt; intros; omega))
  refine ⟨v,⟨⟨pv.toInReply,changed⟩,by rw [wv.regs,gc,gb,ga]; exact p.table,
    by rw [wv.regs,gc,gb,ga]; exact p.table,?_,slot.trans off,k,tail,space,
    data.keep p.args (keep.widen (fun _ h => .inr (.inl h)))⟩,(walk.join hc.cert).join (.one wv.cert)⟩
  have eq : dword a 12 = BitVec.ofNat 32 parent := by
    rw [dword,ga]; change (gpr u 12).setWidth 32 = _
    rw [p.top,u32_narrow]
  rw [wv.regs,gc,gb,eq]
  change (BitVec.ofNat 32 parent + BitVec.ofNat 32 1).setWidth 64 = _
  rw [← BitVec.ofNat_add,u32_widen (by omega)]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.MemberWalk
