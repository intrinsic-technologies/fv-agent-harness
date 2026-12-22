import Harness.Proofs.HighCloseOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing
open Transport (CertWalk CertCursor SafeReturn)
open Doc
open Doc.Close (Base Closed Posted Counters delimiter fieldRange movedRange rowRange
  offset linked afterStore byteWord matchByte)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j a n d kind : Nat} {xs : Bytes} {b : UInt8}

variable [Separate σ]

theorem closing (p : Base s t 0x3672 n i j d xs) (src : gpr t 2 = rawBase) :
    ∃ u, Closed s u n i j d xs ∧ u.external = t.external ∧ CertWalk t u := by
  obtain ⟨a,ha,ga,fa⟩ := x3672 (CertCursor.start (p.site reduceFound))
  obtain ⟨b,hb,gb⟩ := x3675 ha
  have more := p.more
  rw [fa,dword,p.dep,u32_narrow,show (0 : BitVec 32) = BitVec.ofNat 32 0 by rfl,
    Fields.beq32 (by omega) (by decide)] at hb
  by_cases last : d = 0
  · rw [beq_iff_eq.mpr last] at hb
    subst d
    have pb := p.toCore.later hb.toCursor (by intro r _; rw [gb,ga])
    have c : Counters s b.external n i := by rw [hb.mem]; exact p.counters
    exact ⟨b,⟨c.atDepth pb (by rw [gb,ga,p.dep]) more,by rw [gb,ga,src]⟩,hb.mem,hb.cert⟩
  · rw [beq_eq_false_iff_ne.mpr last] at hb
    obtain ⟨c,hc,gc⟩ := x367b hb
    have pc := p.toCore.later hc.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gc,gb,ga] <;> rfl)
    have ctr : Counters s c.external n i := by rw [hc.mem]; exact p.counters
    have dep : gpr c 8 = BitVec.ofNat 64 d := by
      rw [gc,setReg,ite_eq_left rfl,dword,gb,ga,p.dep,u32_narrow,u32_widen (by omega)]
    refine ⟨c,⟨ctr.atDepth ?_ dep more,by rw [gc,gb,ga]; exact src⟩,hc.mem,hc.cert⟩
    rw [ite_eq_right last]
    exact pc

theorem finish (p : Base s t 0x365c n i j d xs) (idx : gpr t 15 = rowIndex i) :
    ∃ u, Posted s t u n i j d i xs ∧ CertWalk t u := by
  obtain ⟨a,ha,ga⟩ := x365c (CertCursor.start (p.site reduceFound)) (p.read 64 8 (by decide) (by decide))
  have first : memLoad t.external (gpr t 5 + (-64#64)) 64 = BitVec.ofNat 64 (i+1) := by
    rw [p.bp]; exact p.next
  rw [first] at ga
  have pa := p.toCore.later ha.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ga] <;> rfl)
  have dest : gpr a 10 + (gpr a 15 <<< (2 : Nat)) + 4 = cell i 4 := by
    have loc : gpr a 15 = rowIndex i := by rw [ga]; exact idx
    rw [pa.regs.rows,loc]; rfl
  obtain ⟨b,wb⟩ := x3660 (pa.site reduceFound)
    (by rw [dest]; exact pa.loaded.write (cell_area p.high (by decide)))
  obtain ⟨pb,db,stored⟩ := afterStore pa wb.toPutBlock dest p.low p.high (by decide)
  rw [ha.mem] at db
  rw [dword,ga,setReg,ite_eq_left rfl,u32_narrow] at stored
  have info := p.counters.move p.args db (fieldRange p.low p.high (by decide) s)
  obtain ⟨c,hc,gc⟩ := x3665 (CertCursor.start (pb.site reduceFound)) (pb.read 96 8 (by decide) (by decide))
  have base : memLoad b.external (gpr b 5 + (-96#64)) 64 = rawBase := by
    rw [pb.bp]; exact info.fixed.base
  rw [base] at gc
  obtain ⟨e,he,ge⟩ := x3669 hc
  obtain ⟨f,hf,gf⟩ := x366b he
  have pf := pb.later hf.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,ge,gc] <;> rfl)
  have addr : gpr f 10 + (gpr f 15 <<< (2 : Nat)) + 16 = cell i 16 := by
    have loc : gpr f 15 = rowIndex i := by rw [gf,ge,gc,wb.regs,ga]; exact idx
    rw [pf.regs.rows,loc]; rfl
  obtain ⟨g,wg⟩ := x366d (pf.site reduceFound)
    (by rw [addr]; exact pf.loaded.write (cell_area p.high (by decide)))
  obtain ⟨pg,dg,last⟩ := afterStore pf wg.toPutBlock addr p.low p.high (by decide)
  rw [hf.mem] at dg
  have y : gpr e 2 = rawBase := by rw [ge,gc]; rfl
  have cx : gpr c 0 = rawAt j := by rw [gc]; exact pb.cursor.here
  have length : dword e 6 - dword e 2 = BitVec.ofNat 32 j := by
    have := pb.cursor.fit
    rw [dword,dword,y,ge,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq,dword,cx,offset (by omega)]
  rw [dword,gf,setReg,ite_eq_left rfl,length,BitVec.setWidth_setWidth_of_le _ (by decide),
    BitVec.setWidth_eq] at last
  obtain ⟨delta,link⟩ := linked p.high db (i := i) stored dg (j := j) last
  have ctr := p.counters.move p.args delta (rowRange s p.low p.high)
  have h := ctr.atDepth pg (d := d) (by rw [wg.regs,gf,ge,gc,wb.regs,ga]; exact p.dep) p.more
  obtain ⟨u,up,eq,walk⟩ := closing h (by rw [wg.regs,gf]; exact y)
  refine ⟨u,⟨up,?_,?_⟩,?_⟩
  · rw [eq]; exact delta.widen (fun _ h => .inl h)
  · rw [eq]; exact link
  · exact ha.cert.join (.cons wb.cert (hf.cert.join (.cons wg.cert walk)))

variable [StackModel σ]

theorem moreOrDone (p : Base s t 0x3704 n i j d xs) (raw : gpr t 2 = rawBase) :
    ∃ u, Closed s u n i j d xs ∧ u.external = t.external ∧ CertWalk t u := by
  obtain ⟨a,ha,ga,fa⟩ := x3704 (CertCursor.start (p.site reduceFound))
  obtain ⟨b,hb,gb⟩ := x3707 ha
  have le := p.more
  rw [fa,p.dep] at hb
  by_cases zero : d = 0
  · subst d
    rw [show BitVec.ofNat 64 0 = 0 from rfl,beq_self_eq_true] at hb
    obtain ⟨c,hc,gc⟩ := x370d hb
    have pc := p.toCore.later hc.toCursor (by intro r _; rw [gc,gb,ga])
    have ctr : Counters s c.external n i := by rw [hc.mem]; exact p.counters
    exact ⟨c,⟨ctr.atDepth pc (by rw [gc,gb,ga,p.dep]) p.more,by rw [gc,gb,ga,raw]⟩,hc.mem,hc.cert⟩
  · have nz : BitVec.ofNat 64 d ≠ 0 := by
      intro h
      have q := congrArg BitVec.toNat h
      change (BitVec.ofNat 64 d).toNat = 0 at q
      rw [BitVec.toNat_ofNat] at q
      omega
    rw [beq_eq_false_iff_ne.mpr nz] at hb
    have pb := p.toCore.later hb.toCursor (by intro r _; rw [gb,ga])
    have ctr : Counters s b.external n i := by rw [hb.mem]; exact p.counters
    refine ⟨b,⟨ctr.atDepth ?_ (by rw [gb,ga,p.dep]) p.more,by rw [gb,ga,raw]⟩,hb.mem,hb.cert⟩
    rw [ite_eq_right zero]
    exact pb

theorem storeParent (p : Base s t 0x36f2 n i j d xs) (raw : gpr t 2 = rawBase)
    (lo : 0 < a) (hi : a ≤ 65536) (idx : gpr t 6 = rowIndex a) :
    ∃ u, Posted s t u n i j d a xs ∧ CertWalk t u := by
  obtain ⟨l,hl,gl⟩ := x36f2 (CertCursor.start (p.site reduceFound)) (p.read 64 8 (by decide) (by decide))
  have first : memLoad t.external (gpr t 5 + (-64#64)) 64 = BitVec.ofNat 64 (i+1) := by
    rw [p.bp]; exact p.next
  rw [first] at gl
  have pl := p.toCore.later hl.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gl] <;> rfl)
  have dest : gpr l 10 + (gpr l 6 <<< (2 : Nat)) + 4 = cell a 4 := by
    have loc : gpr l 6 = rowIndex a := by rw [gl]; exact idx
    rw [pl.regs.rows,loc]; rfl
  obtain ⟨b,wb⟩ := x36f6 (pl.site reduceFound)
    (by rw [dest]; exact pl.loaded.write (cell_area hi (by decide)))
  obtain ⟨pb,db,stored⟩ := afterStore pl wb.toPutBlock dest lo hi (by decide)
  rw [hl.mem] at db
  rw [dword,gl,setReg,ite_eq_left rfl,u32_narrow] at stored
  obtain ⟨c,hc,gc⟩ := x36fb (CertCursor.start (pb.site reduceFound))
  obtain ⟨f,hf,gf⟩ := x36fd hc
  have pf := pb.later hf.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,gc] <;> rfl)
  have addr : gpr f 10 + (gpr f 6 <<< (2 : Nat)) + 16 = cell a 16 := by
    have loc : gpr f 6 = rowIndex a := by rw [gf,gc,wb.regs,gl]; exact idx
    rw [pf.regs.rows,loc]; rfl
  obtain ⟨g,wg⟩ := x36ff (pf.site reduceFound)
    (by rw [addr]; exact pf.loaded.write (cell_area hi (by decide)))
  obtain ⟨pg,dg,last⟩ := afterStore pf wg.toPutBlock addr lo hi (by decide)
  rw [hf.mem] at dg
  have y : gpr c 2 = rawBase := by rw [gc,wb.regs,gl]; exact raw
  have length : dword c 7 - dword c 2 = BitVec.ofNat 32 j := by
    have := pb.cursor.fit
    rw [dword,dword,y,gc,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq,dword,pb.cursor.here,offset (by omega)]
  rw [dword,gf,setReg,ite_eq_left rfl,length,BitVec.setWidth_setWidth_of_le _ (by decide),
    BitVec.setWidth_eq] at last
  obtain ⟨delta,link⟩ := linked hi db (i := i) stored dg (j := j) last
  have ctr := p.counters.move p.args delta (rowRange s lo hi)
  have h := ctr.atDepth pg (d := d) (by rw [wg.regs,gf,gc,wb.regs,gl]; exact p.dep) p.more
  obtain ⟨u,up,eq,walk⟩ := moreOrDone h (by rw [wg.regs,gf]; exact y)
  refine ⟨u,⟨up,?_,?_⟩,?_⟩
  · rw [eq]; exact delta.widen (fun _ h => .inl h)
  · rw [eq]; exact link
  · exact hl.cert.join (.cons wb.cert (hf.cert.join (.cons wg.cert walk)))

theorem parentEnd (p : Doc.Close.Parent s t 0x36e5 n i j d (b::xs))
    (lo : 0 < a) (hi : a ≤ 65536) (idx : gpr t 6 = rowIndex a) :
    ∃ u, Posted s t u n i (j+1) d a xs ∧ CertWalk t u := by
  obtain ⟨c,hc,gc⟩ := x36e5 (CertCursor.start (p.site reduceFound))
  obtain ⟨e,he,ge⟩ := x36e8 hc
  have pe := p.toCore.later he.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [ge,gc] <;> rfl)
  obtain ⟨f,hf,gf⟩ := x36eb (CertCursor.start (pe.site reduceFound))
  have pf := pe.toInReply.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl) (by rw [gf]; rfl)
  obtain ⟨g,wg⟩ := x36ee (pf.site reduceFound)
    (wrSlot pf (k := 88) (by rw [pf.bp]; rfl) (by decide) (by decide))
  obtain ⟨pg,scan,_⟩ := Doc.consume pe.toInReply pe.cursor hf.toCursor (by rw [gf]; rfl)
    (fun r ne => by rw [gf,setReg,ite_eq_right ne]) wg.toPutBlock
  have depth : gpr e 8 = BitVec.ofNat 64 d := by
    rw [ge,setReg,ite_eq_left rfl,gc,setReg,ite_eq_left rfl,p.depth,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have flags : Doc.Flags g n := pe.regs.move (by
    rintro _ (rfl|rfl|rfl|rfl|rfl) <;> rw [wg.regs,gf] <;> rfl)
  have core : Doc.Core s g 0x36f2 n (j+1) xs := ⟨pg.toInReply,flags,scan,by
    have := p.lenRaw; rw [List.length_cons] at this; omega⟩
  have change := pg.diff
  rw [he.mem] at change
  have ctr := p.ctr.move p.args change (movedRange s)
  have h := ctr.atDepth core (d := d) (by rw [wg.regs,gf]; exact depth) (by have := p.more; omega)
  obtain ⟨u,⟨closed,ch,link⟩,walk⟩ := storeParent h (by rw [wg.regs,gf,ge,gc]; exact p.rawReg)
    lo hi (by rw [wg.regs,gf,ge,gc]; exact idx)
  exact ⟨u,⟨closed,(change.widen (fun _ m => .inr m)).trans ch,link⟩,
    he.cert.join (hf.cert.join (.cons wg.cert walk))⟩

theorem checkEnd (exit : HighEpilogue) (p : Doc.Close.Parent s t 0x36bc n i j d (b::xs)) (ch : dword t 7 = byteWord b)
    (top : field32 t.external (nest s d) a) (lo : 0 < a) (lt : a < i)
    (tag : field32 t.external (cell a 0) kind) (ok : kind = 1 ∨ kind = 2)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    if b = delimiter kind then ∃ u, Posted s t u n i (j+1) d a xs ∧ CertWalk s u
    else ∃ u, ReplyDone s u [] ∧ CertWalk s u := by
  have hi : a ≤ 65536 := by have := p.ctr.high; omega
  have addr : gpr t 5 + (gpr t 15 <<< (2 : Nat)) + (-484#64) = nest s d := by
    rw [p.bp,p.depth,nestPrev]
  obtain ⟨c,hc,gc⟩ := x36bc (CertCursor.start (p.site reduceFound))
    (by rw [addr]; exact p.loaded.read (nestArea p.args (by have := p.more; omega)))
  rw [addr,show memLoad _ _ 32 = _ from top,u32_widen (by omega)] at gc
  obtain ⟨e,he,ge⟩ := x36c4 hc
  obtain ⟨f,hf,gf⟩ := x36c8 he
  rw [BitVec.xor_self] at gf
  have pf := p.later hf.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gf,ge,gc] <;> rfl)
  have idx : gpr f 6 = rowIndex a := by rw [gf,ge,gc]; exact rowAddress _
  have slot : gpr f 10 + (gpr f 6 <<< (2 : Nat)) + 0 = cell a 0 := by
    rw [pf.regs.rows,idx]; rfl
  obtain ⟨g,hg,gg,fg⟩ := x36cb (CertCursor.start (pf.site reduceFound))
    (by rw [slot]; exact pf.loaded.read (cell_area hi (by decide)))
  rw [slot,hf.mem,show memLoad _ _ 32 = _ from tag,
    show (1 : BitVec 32) = BitVec.ofNat 32 1 by rfl,Fields.beq32 (by omega) (by decide)] at fg
  obtain ⟨h,hh,gh⟩ := x36d0 hg
  obtain ⟨k,hk,gk⟩ := x36d4 hh
  obtain ⟨l,hl,gl⟩ := x36d8 hk
  obtain ⟨m,hm,gm,fm⟩ := x36dc hl
  obtain ⟨o,ho,go⟩ := x36df hm
  have z : gpr g 8 = 0 := by rw [gg,gf]; rfl
  have val : dword l 7 = byteWord b := by
    rw [dword,gl,gk,gh,gg,gf,ge,gc]; exact ch
  have same : cond m 5 = !decide (b = delimiter kind) := by
    rw [fm,val,dword,gl,setReg,ite_eq_left rfl,dword,gk,setReg,ite_eq_left rfl,
      dword,gh,setReg,ite_eq_left rfl,fg,z]
    exact congrArg (!·) (matchByte b ok)
  rw [same] at ho
  have po := pf.later ho.toCursor (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [go,gm,gl,gk,gh,gg] <;> rfl)
  have path := walk.join (hf.cert.join ho.cert)
  split
  · rename_i yes
    rw [decide_eq_true yes] at po
    obtain ⟨u,⟨closed,diff,link⟩,later⟩ := parentEnd po lo hi (by rw [go,gm,gl,gk,gh,gg]; exact idx)
    rw [ho.mem,hf.mem] at diff
    exact ⟨u,⟨closed,diff,link⟩,path.join later⟩
  · rename_i no
    rw [decide_eq_false no] at po
    exact Checked.InReply.reject ⟨po.toInReply,safe,path⟩ exit

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Closing
