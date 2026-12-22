import Harness.Proofs.HighAtomKindOps
import Harness.Proofs.HighAtomOps
import Harness.Proofs.HighAtomSpec
import Harness.Proofs.HighDocSpaces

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
open Doc.Atom (AtGate Arrived Branch container postPlain)

theorem storeKind : HighStoreKind := by
  intro σ _ _ _ _ _ _ _ s t n i j kind xs ro p pos small walk
  have addr : gpr t 10 + (gpr t 15 <<< (2 : Nat)) + 0 = cell i 0 := by
    rw [p.regs.rows,p.idx]; rfl
  obtain ⟨a,w⟩ := x3602 (p.site reduceFound) (by
    rw [addr]; exact p.loaded.write (cell_area small (by decide)))
  obtain ⟨pa,tag⟩ := (Track.init p.toInReply (SpanAt (cell i 0) 4)).setField
    w.toPutBlock addr pos small (by decide) (fun _ h => h)
  have := cell_nat (k := 0) small (by decide)
  have := p.args.localNat 88 (by decide)
  have := p.args.depth
  have := p.lenRaw
  have r := p.cursor.keep p.args pa.diff (by unfold Moved Doc.pos SpanAt; intros; omega) w.regs
  obtain ⟨c,hc,gc,fc⟩ := x3606 (CertCursor.start (pa.site reduceFound))
  obtain ⟨e,he,ge⟩ := x3609 hc
  rw [fc] at he
  have pe := pa.later he.toCursor (by rw [ge,gc]) (by rw [ge,gc]) (by rw [ge,gc])
  have path := (walk.join (.one w.cert)).join he.cert
  have re := r.move he.mem (by rw [ge,gc]) (by rw [ge,gc])
  have regs := p.regs.move (u := e) (by intro r _; rw [ge,gc,w.regs])
  have atE : field32 e.external (cell i 0) kind := by rw [he.mem]; exact tag.trans p.kindReg
  cases xs with
  | nil =>
    rw [r.eq,decide_eq_false (Nat.lt_irrefl _)] at pe
    have k : n-(ws []).length = j := by simpa [ws] using p.lenRaw.symm
    exact ⟨e,⟨⟨pe.toInReply,regs,by rw [k]; exact re,by rw [k]; exact p.lenRaw⟩,
      by rw [ge,gc,w.regs,p.idx],by rw [dword,ge,gc,w.regs]; exact p.kindReg,
      atE,pe.diff.widen (fun _ h => .inl h)⟩,path⟩
  | cons b xs =>
    rw [decide_eq_true r.less] at pe
    obtain ⟨u,q,cert⟩ := Checked.skipAtom ro pe.toInReply re path
    have clear : field32 u.external (cell i 0) kind :=
      (q.diff.load _ _ (by omega) (by unfold Moved Doc.pos SpanAt; intros; omega)).trans atE
    have core := q.core regs p.lenRaw
    rw [skip,p.lenRaw] at core
    exact ⟨u,⟨core,by rw [q.stable 15 (by decide) (by decide) (by decide),ge,gc,w.regs,p.idx],
      by rw [dword,q.stable 7 (by decide) (by decide) (by decide),ge,gc,w.regs]; exact p.kindReg,
      clear,(pe.diff.widen (fun _ h => Or.inl h)).trans (q.diff.widen (fun _ h => Or.inr h))⟩,cert⟩

theorem gate : HighGate := by
  intro σ _ _ _ _ _ _ _ s t u n i kind xs p small walk
  obtain ⟨a,ha,ga,fa⟩ := x362a (CertCursor.start (p.site reduceFound))
  have pa := p.toCore.later ha.toCursor (by intro r _; rw [ga])
  obtain ⟨c,hc,gc,fc⟩ := x362d ha (pa.read 72 8 (by decide) (by decide))
  obtain ⟨v,hv,gv⟩ := x3631 hc
  rw [fc,fa,p.kindReg,u32_nat (by omega),show (2 : BitVec 32).toNat = 2 by rfl] at hv
  have pv := p.toCore.later hv.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gv,gc,ga] <;> rfl)
  have eq : gpr v 8 = memLoad v.external (frameAt s 72) 64 := by
    rw [gv,gc,pa.bp,ha.mem,hv.mem]; rfl
  refine ⟨v,⟨?_,by rw [gv,gc,ga]; exact p.idx,eq⟩,hv.mem,by rw [dword,gv,gc,ga]; exact p.kindReg,walk.join hv.cert⟩
  split
  · next yes => rw [decide_eq_true yes] at pv; exact pv
  · next no => rw [decide_eq_false no] at pv; exact pv

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {n i j d kind : Nat} {xs : Bytes} {b : UInt8}
variable [Separate σ]

theorem matchEnd (p : AtGate s t 0x363c n i j (b::xs)) (ok : kind = 1 ∨ kind = 2)
    (tag : dword t 7 = BitVec.ofNat 32 kind) (walk : CertWalk s t) :
    ∃ u, AtGate s u (if b = Close.delimiter kind then 0x3655 else 0x370f) n i j (b::xs) ∧
      u.external = t.external ∧ CertWalk s u := by
  obtain ⟨c,hc,gc⟩ := x363c (CertCursor.start (p.site reduceFound))
  obtain ⟨e,he,ge,fe⟩ := x363e hc
  have val : dword c 7 = BitVec.ofNat 32 kind := by rw [dword,gc]; exact tag
  rw [val,show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,Fields.beq32 (by omega) (by decide)] at fe
  obtain ⟨f,hf,gf⟩ := x3641 he
  obtain ⟨g,hg,gg⟩ := x3644 hf
  obtain ⟨h,hh,gh⟩ := x3647 hg
  have ph := p.toCore.later hh.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gh,gg,gf,ge,gc] <;> rfl)
  obtain ⟨l,hl,gl⟩ := x364a hh (ph.cursor.rd ph.toInReply)
  obtain ⟨y,hy,gy,fy⟩ := x364d hl
  obtain ⟨u,hu,gu⟩ := x364f hy
  have zero : gpr e 2 = 0 := by rw [ge,gc,BitVec.xor_self]; rfl
  have byte : dword l 6 = Close.byteWord b := by
    rw [dword,gl,setReg,ite_eq_left rfl,ph.cursor.byte,BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq]; rfl
  have condEq : cond y 5 = !decide (b = Close.delimiter kind) := by
    rw [fy,byte,dword,gl,setReg,ite_eq_right (by decide),gh,setReg,ite_eq_left rfl,
      dword,gg,setReg,ite_eq_left rfl,dword,gf,setReg,ite_eq_left rfl,fe,zero]
    exact congrArg (!·) (Close.matchByte b ok)
  rw [condEq] at hu
  have pu := p.toCore.later hu.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gu,gy,gl,gh,gg,gf,ge,gc] <;> rfl)
  refine ⟨u,⟨?_,by rw [gu,gy,gl,gh,gg,gf,ge,gc]; exact p.idx,
    by rw [hu.mem,gu,gy,gl,gh,gg,gf,ge,gc]; exact p.dep⟩,hu.mem,walk.join hu.cert⟩
  split
  · next yes => rw [decide_eq_true yes] at pu; exact pu
  · next no => rw [decide_eq_false no] at pu; exact pu

theorem bracket (p : AtGate s t 0x3633 n i j xs) (ok : kind = 1 ∨ kind = 2)
    (tag : dword t 7 = BitVec.ofNat 32 kind) (walk : CertWalk s t) :
    if xs.head? = some (Close.delimiter kind) then
      ∃ u, AtGate s u 0x365c n i (j+1) xs.tail ∧ Changed t.external u.external (Moved s) ∧ CertWalk s u
    else ∃ u, AtGate s u 0x370f n i j xs ∧ Changed t.external u.external (Moved s) ∧ CertWalk s u := by
  obtain ⟨a,ha,ga,fa⟩ := x3633 (CertCursor.start (p.site reduceFound))
  obtain ⟨c,hc,gc⟩ := x3636 ha
  rw [fa] at hc
  have pc : AtGate s c _ n i j xs := ⟨p.toCore.later hc.toCursor (by intro _ _; rw [gc,ga]),
    by rw [gc,ga,p.idx],by rw [hc.mem,gc,ga,p.dep]⟩
  cases xs with
  | nil =>
    rw [p.cursor.eq,beq_self_eq_true] at pc
    simp only [List.head?_nil,reduceCtorEq,ite_false]
    exact ⟨c,pc,by rw [hc.mem]; exact Changed.refl,walk.join hc.cert⟩
  | cons b xs =>
    rw [beq_eq_false_iff_ne.mpr p.cursor.neq] at pc
    obtain ⟨e,pe,me,path⟩ := matchEnd pc ok (by rw [dword,gc,ga]; exact tag) (walk.join hc.cert)
    rw [hc.mem] at me
    simp only [List.head?_cons,Option.some.injEq,List.tail_cons]
    split
    · rename_i yes
      rw [ite_eq_left yes] at pe
      obtain ⟨f,hf,gf⟩ := x3655 (CertCursor.start (pe.site reduceFound))
      have pf := pe.toInReply.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl)
        (by rw [gf]; rfl)
      obtain ⟨u,w⟩ := x3658 (pf.site reduceFound) (wrSlot pf (k := 88)
        (by rw [pf.bp]; rfl) (by decide) (by decide))
      obtain ⟨pu,r,same⟩ := consume pe.toInReply pe.cursor hf.toCursor (by rw [gf]; rfl)
        (by intro y ne; rw [gf,setReg,ite_eq_right ne]) w.toPutBlock
      have flags := pe.regs.move (u := u) (by
        rintro _ (rfl|rfl|rfl|rfl|rfl) <;> exact same _ (by decide))
      have len := pe.lenRaw
      rw [List.length_cons] at len
      have dep := untouched p.args (i := 88) (k := 72) pu.diff (by decide)
        (by decide) (by decide)
      exact ⟨u,⟨⟨pu.toInReply,flags,r,by omega⟩,(same 15 (by decide)).trans pe.idx,
        by rw [same 8 (by decide),pe.dep,dep]⟩,by rw [← me]; exact pu.diff,(path.join hf.cert).join (.one w.cert)⟩
    · rename_i no
      rw [ite_eq_right no] at pe
      exact ⟨e,pe,by rw [me]; exact Changed.refl,path⟩

variable [StackModel σ]

theorem openToken (p : Branch s t (if kind = 1 then 0x33b9 else 0x339a) n i j d b xs)
    (ok : kind = 1 ∨ kind = 2) (walk : CertWalk s t) :
    ∃ u, Arrived s u n i (j+1) kind xs ∧ Changed t.external u.external (Moved s) ∧ CertWalk s u := by
  rcases ok with rfl|rfl
  · change Branch s t 0x33b9 n i j d b xs at p
    obtain ⟨a,ha,ga⟩ := x33b9 (CertCursor.start (p.site atomFound))
    have pa := p.toInReply.later ha.toCursor (by rw [ga]; rfl) (by rw [ga]; rfl)
      (by rw [ga]; rfl)
    obtain ⟨c,w⟩ := x33bc (pa.site atomFound) (wrSlot pa (k := 88)
      (by rw [pa.bp]; rfl) (by decide) (by decide))
    obtain ⟨pc,r,same⟩ := consume p.toInReply p.cursor ha.toCursor (by rw [ga]; rfl)
      (by intro y ne; rw [ga,setReg,ite_eq_right ne]) w.toPutBlock
    have flags := p.regs.move (u := c) (by
      rintro _ (rfl|rfl|rfl|rfl|rfl) <;> exact same _ (by decide))
    have len := p.lenRaw
    rw [List.length_cons] at len
    have core : Doc.Core s c 0x33c0 n (j+1) xs := ⟨pc.toInReply,flags,r,by omega⟩
    obtain ⟨e,he,ge⟩ := x33c0 (CertCursor.start (pc.site atomFound))
    obtain ⟨u,hu,gu⟩ := x33c5 he
    exact ⟨u,⟨core.later hu.toCursor (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gu,ge] <;> rfl),
      by rw [gu,ge]; exact (same 15 (by decide)).trans p.index,
      by rw [dword,gu,ge]; rfl⟩,by rw [hu.mem]; exact pc.diff,
      ((walk.join ha.cert).join (.one w.cert)).join hu.cert⟩
  · change Branch s t 0x339a n i j d b xs at p
    obtain ⟨a,ha,ga⟩ := x339a (CertCursor.start (p.site atomFound))
    have pa := p.toInReply.later ha.toCursor (by rw [ga]; rfl) (by rw [ga]; rfl)
      (by rw [ga]; rfl)
    obtain ⟨c,w⟩ := x339d (pa.site atomFound) (wrSlot pa (k := 88)
      (by rw [pa.bp]; rfl) (by decide) (by decide))
    obtain ⟨pc,r,same⟩ := consume p.toInReply p.cursor ha.toCursor (by rw [ga]; rfl)
      (by intro y ne; rw [ga,setReg,ite_eq_right ne]) w.toPutBlock
    have flags := p.regs.move (u := c) (by
      rintro _ (rfl|rfl|rfl|rfl|rfl) <;> exact same _ (by decide))
    have len := p.lenRaw
    rw [List.length_cons] at len
    have core : Doc.Core s c 0x33a1 n (j+1) xs := ⟨pc.toInReply,flags,r,by omega⟩
    obtain ⟨e,he,ge⟩ := x33a1 (CertCursor.start (pc.site atomFound))
    obtain ⟨u,hu,gu⟩ := x33a6 he
    exact ⟨u,⟨core.later hu.toCursor (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gu,ge] <;> rfl),
      by rw [gu,ge]; exact (same 15 (by decide)).trans p.index,
      by rw [dword,gu,ge]; rfl⟩,by rw [hu.mem]; exact pc.diff,
      ((walk.join ha.cert).join (.one w.cert)).join hu.cert⟩

theorem openContainer (ro : Constants s.external)
    (p : Branch s t (if kind = 1 then 0x33b9 else 0x339a) n i j d b xs)
    (ok : kind = 1 ∨ kind = 2) (walk : CertWalk s t) :
    ∃ u, Doc.Atom.Post s t u n i j (container kind xs) ∧ CertWalk s u := by
  obtain ⟨u,pu,du,cu⟩ := openToken p ok walk
  obtain ⟨v,pv,cv⟩ := storeKind ro pu p.saved.low p.saved.high cu
  obtain ⟨w,pw,mem,val,cw⟩ := gate pv (by omega) cv
  rw [ite_eq_left (by omega)] at pw
  have result := bracket pw ok val cw
  have diff : Changed t.external w.external (Number.Writes s i) := by
    rw [mem]
    exact (du.widen (fun _ h => Or.inl h)).trans (pv.diff.widen (fun _ h =>
      h.elim (fun x => .inr (.inr x)) (fun x => .inl x)))
  have := p.saved.high
  have := cell_nat p.saved.high (k := 0) (by decide)
  have := p.args.localNat 88 (by decide)
  have := p.args.depth
  have mark : field32 w.external (cell i 0) kind := by rw [mem]; exact pv.tag
  unfold container
  dsimp only
  split at result
  · rename_i yes
    rw [ite_eq_left yes]
    obtain ⟨y,py,dy,cy⟩ := result
    have len := py.lenRaw
    rw [show n-(ws xs).length + 1 = n-(ws xs).tail.length by omega] at py
    exact ⟨y,postPlain p.saved py
      ((dy.load _ _ (by omega) (by unfold Moved pos SpanAt; intros; omega)).trans mark)
      (diff.trans (dy.widen (fun _ h => Or.inl h))) rfl,cy⟩
  · rename_i no
    rw [ite_eq_right no]
    obtain ⟨y,py,dy,cy⟩ := result
    exact ⟨y,postPlain p.saved py
      ((dy.load _ _ (by omega) (by unfold Moved pos SpanAt; intros; omega)).trans mark)
      (diff.trans (dy.widen (fun _ h => Or.inl h))) rfl,cy⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
