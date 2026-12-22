import Harness.Proofs.HighAtomValueOps
import Harness.Proofs.HighAtomKind
import Harness.Proofs.HighDocReject
import Harness.Proofs.HighAtomCallSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
open Transport (CertWalk CertCursor SafeReturn)
open Doc
open Doc.Atom (BeforeQuote SavedWords AfterQuote Branch QuoteWrite Arrived stringData widenWrites)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {n i j k d : Nat} {xs : Bytes} {b : UInt8}

variable [Separate σ]

theorem saveQuote (p : Branch s t 0x3444 n i j d 34 xs) : ∃ u, BeforeQuote s t u n i ∧ CertWalk t u := by
  obtain ⟨a,ha,ga⟩ := x3444 (CertCursor.start (p.site atomFound))
  obtain ⟨b,hb,gb⟩ := x3448 ha
  have off : gpr a 6 + 0xc = cell i 12 := by
    rw [ga,p.regs.rows,p.index,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]; rfl
  rw [off] at gb
  obtain ⟨c,hc,gc⟩ := x344c hb
  have pc := Track.init (p.toInReply.later hc.toCursor (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)) (SavedWords s)
  obtain ⟨e,we⟩ := x3450 (pc.site atomFound) (pc.wr (pc.address 104) (by decide) (by decide))
  obtain ⟨pe,size⟩ := pc.save we.toPutBlock (pc.address 104) (by decide) (by decide) (fun _ h => .inl h)
  obtain ⟨r,hr,gr⟩ := x3454 (CertCursor.start (pe.site atomFound))
  have pr := pe.later hr.toCursor (by rw [gr]; rfl) (by rw [gr]; rfl) (by rw [gr]; rfl)
  obtain ⟨g,wg⟩ := x3457 (pr.site atomFound) (pr.wr (pr.address 56) (by decide) (by decide))
  obtain ⟨pg,model⟩ := pr.save wg.toPutBlock (pr.address 56) (by decide) (by decide) (fun _ h => .inr h)
  obtain ⟨u,hu,gu⟩ := x345b (CertCursor.start (pg.site atomFound))
  have pu := pg.later hu.toCursor (by rw [gu]; rfl) (by rw [gu]; rfl) (by rw [gu]; rfl)
  have := p.args.localNat 104 (by decide)
  have := p.args.localNat 56 (by decide)
  have := p.args.depth
  have := p.args.room.2
  have diff : Changed r.external g.external (SpanAt (frameAt s 56) 8) := by
    rw [wg.mem,pr.address 56]; exact change _ _ _ (by omega)
  rw [hc.mem] at pu
  refine ⟨u,⟨pu,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    (((hc.cert.join (.one we.cert)).join hr.cert).join (.one wg.cert)).join hu.cert⟩
  · rw [hu.mem,diff.load _ _ (by omega) (by unfold SpanAt; intros; omega),hr.mem,size,gc,gb,ga]
    exact p.regs.len
  · rw [hu.mem,model,gr,we.regs,gc,gb,ga]; exact p.regs.model
  · rw [gu,wg.regs,gr,we.regs,gc,gb,ga]; exact p.regs.out
  · rw [gu,wg.regs,gr,we.regs,gc,gb,ga]; exact p.regs.rows
  · rw [gu,wg.regs,gr,we.regs,gc,gb,ga]; exact p.regs.base
  · rw [gu,wg.regs,gr,we.regs,gc,gb,ga]; exact p.index
  · rw [gu,wg.regs,gr,we.regs,gc]
    change gpr b 5 + (-96#64) = _
    rw [gb,ga]; exact congrArg (fun x => x + (-96#64)) p.bp
  · rw [gu,wg.regs,gr,we.regs,gc,gb]; rfl

variable [StackModel σ]

theorem callQuoted (call : HighQuoteCall) (ro : Constants s.external)
    (p : Branch s t 0x3444 n i j d 34 xs) (valid : text (34::xs) = true)
    (q : BeforeQuote s t u n i) (walk : CertWalk s u) :
    ∃ v k, AfterQuote s t u v n i j k xs ∧ CertWalk s v := by
  obtain ⟨w,hw,edge⟩ := x345e (q.site atomFound) q.pushRoom
  have inv := q.invoke ro hw (Nat.lt_of_lt_of_le (by decide) q.wide)
  have := p.saved.low
  have := p.saved.high
  have := cell_nat (k := 12) p.saved.high (by decide)
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 104 (by decide)
  have := p.args.localNat 56 (by decide)
  have := p.args.localNat 88 (by decide)
  have := p.args.localNat 80 (by decide)
  have := p.args.localNat 96 (by decide)
  have := q.spNat
  have := p.cursor.fit
  have := p.lenRaw
  have := rawAt_nat (i := j) (by omega)
  have base := (q.diff.load (frameAt s 96) 64 (by omega)
    (by unfold SavedWords SpanAt; intros; omega)).trans p.saved.fixed.base
  have here := (q.diff.load (pos s) 64 (by unfold pos; omega)
    (by unfold SavedWords SpanAt pos; intros; omega)).trans p.cursor.ptr
  have last := (q.diff.load (frameAt s 80) 64 (by omega)
    (by unfold SavedWords SpanAt; intros; omega)).trans p.saved.fixed.last
  have src := q.diff.bytes p.cursor.src (by omega) (by unfold SavedWords SpanAt; intros; omega)
  have bound : n ≤ 4194304 := by omega
  obtain ⟨v,k,r,cv⟩ := call q.toInReply inv q.cur q.dest (.inr (by omega))
    base here last src p.lenRaw bound valid (by decide) (walk.join (.one edge))
  have := r.upper
  have keep (a : Nat) (ha : a = 104 ∨ a = 56 ∨ a = 80) :
      memLoad v.external (frameAt s a) 64 = memLoad u.external (frameAt s a) 64 := by
    have := p.args.localNat a (by omega)
    exact r.changed.load _ _ (by omega)
      (by unfold QuotedWrites Spills Moved pos SpanAt; intros; omega)
  refine ⟨v,k,⟨r,(keep 104 (by decide)).trans q.sizeSlot,(keep 56 (by decide)).trans q.modelSlot,
    (keep 80 (by decide)).trans last,(r.call.saved 12 (by decide)).trans q.out,
    (r.call.saved 13 (by decide)).trans q.rows,(r.call.saved 14 (by decide)).trans q.raw,
    (r.call.saved 15 (by decide)).trans q.idx,bound,?_⟩,cv⟩
  exact (q.diff.widen (fun _ h => h.elim (fun h => .inr (.inl h))
    (fun h => .inr (.inr (.inl h))))).trans
    (r.changed.widen (by
      intro a ha
      rcases ha with spill|moved|slot|bytes
      · left; unfold Spills at spill; omega
      · exact .inr (.inr (.inr (.inl moved)))
      · exact .inr (.inr (.inr (.inr (.inl slot))))
      · exact .inr (.inr (.inr (.inr (.inr (by omega)))))))

def QuotedResult (s t : X86.State σ) (n i j : Nat) : Option (Bytes × Bytes) → Prop
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some (bs,rest) => ∃ u k tail,
      Arrived s u n i k 3 tail ∧ ws tail = rest ∧ Changed t.external u.external (QuoteWrite s i j) ∧
      j+1+bs.length < k ∧ field32 u.external (cell i 12) (j+1) ∧ CText u.external (tokenAt j) bs ∧
      CertWalk s u

theorem returned (q : AfterQuote s t u v n i j k xs)
    (exit : HighEpilogue) (safe : SafeReturn (stackTop s)) (walk : CertWalk s v) :
    QuotedResult s t n i j (quoteResult n (34::xs)) := by
  obtain ⟨a,ha,ga⟩ := x3463 (CertCursor.start (q.site atomFound))
  have pa := q.toInReply.later ha.toCursor (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,hb,gb⟩ := x3466 (CertCursor.start (pa.site atomFound)) (pa.read 56 8 (by decide) (by decide))
  rw [ha.mem,pa.bp] at gb
  have model : memLoad v.external (frameAt s 56) 64 = modelBase := q.modelSlot
  have pb := pa.later hb.toCursor (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,hc,gc⟩ := x346a (CertCursor.start (pb.site atomFound)) (pb.read 104 8 (by decide) (by decide))
  rw [hb.mem,ha.mem,pb.bp] at gc
  obtain ⟨e,he,ge,fe⟩ := x346e hc
  obtain ⟨g,hg,gg⟩ := x3470 he
  have ret : dword c 0 = dword v 0 := by rw [dword,gc,gb,ga]; rfl
  rw [fe,ret,dword,q.call.result] at hg
  have pg := pb.later hg.toCursor (by rw [gg,ge,gc]; rfl) (by rw [gg,ge,gc]; rfl) (by rw [gg,ge,gc]; rfl)
  have path := ((walk.join ha.cert).join hb.cert).join hg.cert
  cases res : quoteResult n (34::xs) with
  | none =>
    rw [res] at pg
    exact Checked.reject pg exit safe path
  | some pair =>
    obtain ⟨bs,rest⟩ := pair
    rw [res] at pg
    obtain ⟨sz,slot,src,now,tail,len,more,wsEq⟩ := q.success bs rest res
    have mem := hg.mem.trans (hb.mem.trans ha.mem)
    obtain ⟨h,hh,gh⟩ := x3476 (CertCursor.start (pg.site atomFound))
    have ph := pg.later hh.toCursor (by rw [gh]; rfl) (by rw [gh]; rfl) (by rw [gh]; rfl)
    obtain ⟨r,hr,gr⟩ := x3479 (CertCursor.start (ph.site atomFound)) (ph.read 88 8 (by decide) (by decide))
    rw [hh.mem,mem,ph.bp] at gr
    have pr := ph.later hr.toCursor (by rw [gr]; rfl) (by rw [gr]; rfl) (by rw [gr]; rfl)
    obtain ⟨w,hw,gw⟩ := x347d (CertCursor.start (pr.site atomFound)) (pr.read 80 8 (by decide) (by decide))
    rw [hr.mem,hh.mem,mem,pr.bp] at gw
    obtain ⟨y,hy,gy⟩ := x3481 hw
    obtain ⟨z,hz,gz⟩ := x3486 hy
    have pz := pr.later hz.toCursor (by rw [gz,gy,gw]; rfl) (by rw [gz,gy,gw]; rfl) (by rw [gz,gy,gw]; rfl)
    have zv := hz.mem.trans (hr.mem.trans (hh.mem.trans mem))
    have regs : Doc.Flags z n := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [gz,gy,gw,gr,gh,gg,ge,gc,gb,ga]; exact q.rows
      · rw [gz,gy,gw,gr,gh,gg,ge,gc,gb,ga]; exact q.raw
      · rw [gz,gy,gw,gr,gh,gg,ge,gc,gb]; exact model
      · rw [gz,gy,gw,gr,gh,gg,ge,gc,gb,ga]; exact q.out
      · rw [gz,gy,gw,gr,gh,gg,ge,gc]; exact q.sizeSlot
    have scan : Doc.Scan s z k tail :=
      ⟨by rw [len]; exact q.fit,zv.symm ▸ more,by rw [gz,gy,gw,gr]; exact now,
        by rw [len,gz,gy,gw]; exact q.last,zv.symm ▸ now⟩
    exact ⟨z,k,tail,⟨⟨pz,regs,scan,len⟩,by rw [gz,gy,gw,gr,gh,gg,ge,gc,gb,ga]; exact q.idx,
      by rw [dword,gz,gy]; rfl⟩,wsEq,zv.symm ▸ q.diff,sz,zv.symm ▸ slot,zv.symm ▸ src,
      ((path.join hh.cert).join hr.cert).join hz.cert⟩

theorem quoted (call : HighQuoteCall) (ro : Constants s.external) (p : Branch s t 0x3444 n i j d 34 xs)
    (valid : text (34::xs) = true)
    (exit : HighEpilogue) (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    QuotedResult s t n i j (quoteResult n (34::xs)) := by
  obtain ⟨u,q,cu⟩ := saveQuote p
  obtain ⟨v,k,r,cv⟩ := callQuoted call ro p valid q (walk.join cu)
  exact returned r exit safe cv

def ReadResult (s t : X86.State σ) (n i j : Nat) : Option Doc.Atom.Output → Prop
  | none => ∃ u, ReplyDone s u [] ∧ CertWalk s u
  | some o => ∃ u, Doc.Atom.Post s t u n i j o ∧ CertWalk s u

theorem stringBranch (call : HighQuoteCall) (ro : Constants s.external) (p : Branch s t 0x3444 n i j d 34 xs)
    (valid : text (34::xs) = true)
    (exit : HighEpilogue) (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    ReadResult s t n i j ((quoteResult n (34::xs)).map fun (bs,rest) => ⟨3,some bs,.str bs,false,rest⟩) := by
  have run := quoted call ro p valid exit safe walk
  cases eq : quoteResult n (34::xs) with
  | none => rw [eq] at run; exact run
  | some pair =>
    obtain ⟨bs,rest⟩ := pair
    rw [eq,QuotedResult] at run
    obtain ⟨u,k,tail,arrived,rfl,diff,size,slot,src,cu⟩ := run
    obtain ⟨v,tagged,cv⟩ := storeKind ro arrived p.saved.low p.saved.high cu
    have data := stringData tagged p.saved.high arrived.lenRaw size slot src
    obtain ⟨w,finished,same,_,cw⟩ := gate tagged (by decide) cv
    have change : Changed t.external v.external (Doc.Atom.Writes s i j) := by
      apply (diff.widen (Q := Doc.Atom.Writes s i j) (fun _ h => .inl h)).trans
      exact tagged.diff.widen (fun k h => h.elim (fun tag => .inr tag)
        (fun moved => widenWrites s i j k (.inl moved)))
    rw [Option.map_some,ReadResult]
    exact ⟨w,⟨finished,by rw [same]; exact change,by rw [same]; exact data⟩,cw⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
