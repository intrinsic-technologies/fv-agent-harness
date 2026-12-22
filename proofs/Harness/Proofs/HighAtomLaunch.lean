import Harness.Proofs.HighAtomOps
import Harness.Proofs.HighDocReject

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
open Doc.Atom (Start Saved Marked Branch destination branch branch_byte)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {n i j d : Nat} {xs : Bytes} {b : UInt8}

variable [Separate σ]

theorem mark (p : Start s t n i j d xs) :
    ∃ u, Doc.Core s u 0x3349 n j xs ∧ Changed t.external u.external (SpanAt (cell i 12) 4) ∧
      field32 u.external (cell i 12) j ∧ gpr u 15 = rowIndex i ∧ CertWalk t u := by
  obtain ⟨a,ha,ga⟩ := x3335 (CertCursor.start (p.site atomFound)) (p.read 96 4 (by decide) (by decide))
  obtain ⟨c,hc,gc⟩ := x3338 ha
  obtain ⟨e,he,ge⟩ := x333a hc
  have pe := p.toCore.later he.toCursor (by intro r hr; rcases hr with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [ge,gc,ga] <;> rfl)
  have base : memLoad t.external (gpr t 5 + (-96#64)) 32 = rawBase.setWidth 32 := by
    rw [p.bp,Fields.truncLoad]; exact congrArg (BitVec.setWidth 32) p.fixed.base
  have val : dword e 6 = BitVec.ofNat 32 j := by
    have s6 : gpr c 6 = (dword a 0).setWidth 64 := by rw [gc]; rfl
    have s2 : gpr c 2 = (rawBase.setWidth 32).setWidth 64 := by rw [gc,ga,base]; rfl
    have s0 : dword a 0 = (rawAt j).setWidth 32 := by
      rw [dword,ga]; exact congrArg (BitVec.setWidth 32) p.cursor.here
    rw [dword,ge]
    change ((dword c 6 - dword c 2).setWidth 64).setWidth 32 = _
    simp only [dword,s6,s2,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]
    exact (congrArg (fun x => x - rawBase.setWidth 32) s0).trans (cursorDiff j)
  obtain ⟨f,hf,gf⟩ := x333c he (pe.read 48 8 (by decide) (by decide))
  obtain ⟨g,hg,gg⟩ := x3340 hf
  have pg := p.toCore.later hg.toCursor (by intro r hr; rcases hr with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gg,gf,ge,gc,ga] <;> rfl)
  have load : memLoad e.external (gpr e 5 + (-48#64)) 64 = BitVec.ofNat 64 i := by
    rw [pe.bp,he.mem]; exact p.row
  have idx : gpr g 15 = rowIndex i := by rw [gg,gf,load]; exact rowAddress i
  have addr : gpr g 10 + (gpr g 15 <<< (2 : Nat)) + 0xc = cell i 12 := by
    rw [pg.regs.rows,idx]; rfl
  obtain ⟨u,w⟩ := x3344 (pg.site atomFound) (by
    rw [addr]; exact pg.loaded.write (cell_area p.high (by decide)))
  obtain ⟨pu,field⟩ := (Track.init pg.toInReply (SpanAt (cell i 12) 4)).setField
    w.toPutBlock addr p.low p.high (by decide) (fun _ h => h)
  have := p.high
  have := cell_nat (k := 12) p.high (by decide)
  have := p.args.localNat 88 (by decide)
  have := p.args.depth
  have r := pg.cursor.keep pg.args pu.diff (by unfold Moved pos SpanAt; intros; omega) w.regs
  have diff := pu.diff
  rw [hg.mem] at diff
  exact ⟨u,⟨pu.toInReply,pg.regs.move (by intro r _; rw [w.regs]),r,p.lenRaw⟩,diff,
    field.trans (by rw [dword,gg,gf]; exact val),by rw [w.regs,idx],hg.cert.join (.one w.cert)⟩

theorem storeNext (p : Start s t n i j d (b::xs)) (q : Doc.Core s u 0x3352 n j (b::xs))
    (diff : Changed t.external u.external (SpanAt (cell i 12) 4))
    (first : field32 u.external (cell i 12) j) (idx : gpr u 15 = rowIndex i) :
    ∃ v, Doc.Core s v 0x335d n j (b::xs) ∧ Changed t.external v.external (Marked s i) ∧
      Saved s v.external n i j d ∧ gpr v 15 = rowIndex i ∧ CertWalk u v := by
  have := p.high
  have := cell_nat (k := 12) p.high (by decide)
  have := p.args.localNat 48 (by decide)
  have := p.args.localNat 64 (by decide)
  have := p.args.localNat 88 (by decide)
  have := p.args.room.2
  have := p.args.depth
  have load : memLoad u.external (gpr u 5 + (-48#64)) 64 = BitVec.ofNat 64 i := by
    rw [q.bp]
    exact (diff.load (frameAt s 48) _ (by omega) (by unfold SpanAt; intros; omega)).trans p.row
  obtain ⟨a,ha,ga⟩ := x3352 (CertCursor.start (q.site atomFound)) (q.read 48 8 (by decide) (by decide))
  obtain ⟨c,hc,gc⟩ := x3356 ha
  have pc := q.later hc.toCursor (by intro r hr; rcases hr with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gc,ga] <;> rfl)
  have val : gpr c 2 = BitVec.ofNat 64 (i+1) := by
    rw [gc,ga,load,BitVec.ofNat_add]; rfl
  obtain ⟨v,w⟩ := x3359 (pc.site atomFound) (wrSlot pc.toInReply
    (k := 64) (by rw [pc.bp]; rfl) (by decide) (by decide))
  obtain ⟨pv,next⟩ := saveOne pc.toInReply w.toPutBlock (k := 64) (by rw [pc.bp]; rfl)
    (by decide) (by decide)
  have r := pc.cursor.keep pc.args pv.diff (by unfold Moved pos SpanAt; intros; omega) w.regs
  have post := pv.diff
  rw [hc.mem] at post
  have both : Changed t.external v.external (Marked s i) :=
    (diff.widen (fun _ h => Or.inl h)).trans (post.widen (fun _ h => Or.inr h))
  have slot : field32 v.external (cell i 12) j :=
    (post.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans first
  exact ⟨v,⟨pv.toInReply,pc.regs.move (by intro _ _; rw [w.regs]),r,q.lenRaw⟩,both,
    p.save both (next.trans val) slot,by rw [w.regs,gc,ga]; exact idx,hc.cert.join (.one w.cert)⟩

variable [StackModel σ]

theorem route (p : Doc.Core s t 0x3366 n j xs) (val : dword t 7 = b.toBitVec.setWidth 32) :
    ∃ u, Doc.Core s u (destination b) n j xs ∧ u.external = t.external ∧
      gpr u = gpr t ∧ CertWalk t u := by
  suffices ∃ u pc, CertCursor atomCode t u pc ∧ pc = branch (dword t 7) ∧ gpr u = gpr t by
    obtain ⟨u,pc,h,hpc,g⟩ := this
    rw [val,branch_byte] at hpc
    subst pc
    exact ⟨u,p.later h.toCursor (by intro r _; rw [g]),h.mem,g,h.cert⟩
  unfold branch dword
  obtain ⟨a,ha,ga,fa⟩ := x3366 (CertCursor.start (p.site atomFound))
  obtain ⟨c,hc,gc⟩ := x3369 ha
  rw [fa,dword] at hc
  rw [ga] at gc
  split <;> rename_i eq
  · rw [ite_eq_left eq] at hc
    obtain ⟨d,hd,gd,fd⟩ := x337f hc
    obtain ⟨e,he,ge⟩ := x3382 hd
    rw [fd,dword,gc] at he
    rw [gd,gc] at ge
    split <;> rename_i q
    · rw [ite_eq_left q] at he; exact ⟨_,_,he,rfl,ge⟩
    rw [ite_eq_right q] at he
    obtain ⟨f,hf,gf,ff⟩ := x3388 he
    obtain ⟨g,hg,gg⟩ := x338b hf
    rw [ff,dword,ge] at hg
    rw [gf,ge] at gg
    split <;> rename_i neg
    · rw [ite_eq_left neg] at hg; exact ⟨_,_,hg,rfl,gg⟩
    rw [ite_eq_right neg] at hg
    obtain ⟨h,hh,gh,fh⟩ := x3391 hg
    obtain ⟨u,hu,gu⟩ := x3394 hh
    rw [fh,dword,gg] at hu
    exact ⟨_,_,hu,rfl,gu.trans (gh.trans gg)⟩
  rw [ite_eq_right eq] at hc
  obtain ⟨d,hd,gd,fd⟩ := x336b hc
  obtain ⟨e,he,ge⟩ := x336e hd
  rw [fd,dword,gc] at he
  rw [gd,gc] at ge
  split <;> rename_i high
  · rw [ite_eq_left high] at he
    obtain ⟨f,hf,gf,ff⟩ := x33ab he
    obtain ⟨g,hg,gg⟩ := x33ae hf
    rw [ff,dword,ge] at hg
    rw [gf,ge] at gg
    split <;> rename_i yes
    · rw [ite_eq_left yes] at hg; exact ⟨_,_,hg,rfl,gg⟩
    rw [ite_eq_right yes] at hg
    obtain ⟨h,hh,gh,fh⟩ := x33b0 hg
    obtain ⟨u,hu,gu⟩ := x33b3 hh
    rw [fh,dword,gg] at hu
    exact ⟨_,_,hu,rfl,gu.trans (gh.trans gg)⟩
  rw [ite_eq_right high] at he
  obtain ⟨f,hf,gf,ff⟩ := x3370 he
  obtain ⟨g,hg,gg⟩ := x3373 hf
  rw [ff,dword,ge] at hg
  rw [gf,ge] at gg
  split <;> rename_i no
  · rw [ite_eq_left no] at hg; exact ⟨_,_,hg,rfl,gg⟩
  rw [ite_eq_right no] at hg
  obtain ⟨h,hh,gh,fh⟩ := x3375 hg
  obtain ⟨l,hl,gl⟩ := x3378 hh
  rw [fh,dword,gg] at hl
  rw [gh,gg] at gl
  split <;> rename_i nul
  · rw [ite_eq_left nul] at hl; exact ⟨_,_,hl,rfl,gl⟩
  rw [ite_eq_right nul] at hl
  obtain ⟨u,hu,gu⟩ := x337a hl
  exact ⟨_,_,hu,rfl,gu.trans gl⟩

theorem fetch (p : Doc.Core s t 0x335d n j (b::xs)) (saved : Saved s t.external n i j d)
    (idx : gpr t 15 = rowIndex i) :
    ∃ u, Branch s u (destination b) n i j d b xs ∧ u.external = t.external ∧ CertWalk t u := by
  obtain ⟨a,ha,ga⟩ := x335d (CertCursor.start (p.site atomFound)) (p.cursor.rd p.toInReply)
  obtain ⟨c,hc,gc⟩ := x3360 ha
  obtain ⟨e,he,ge⟩ := x3364 hc
  rw [BitVec.xor_self] at ge
  have pe := p.later he.toCursor (by intro r hr; rcases hr with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [ge,gc,ga] <;> rfl)
  have byte : octet a 6 = b.toBitVec := by
    rw [octet,ga,setReg,ite_eq_left rfl,setWidth_mergeGPR8,p.cursor.byte]
  have val : dword e 7 = b.toBitVec.setWidth 32 := by
    rw [dword,ge,gc,byte]
    exact BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64) |>.trans (BitVec.setWidth_eq _)
  obtain ⟨u,pu,m,g,path⟩ := route pe val
  have eq := m.trans he.mem
  exact ⟨u,⟨pu,eq.symm ▸ saved,by rw [g,ge,gc,ga]; exact idx,by rw [g,ge]; rfl,
    by rw [octet,g,ge,gc]; exact byte⟩,eq,he.cert.join path⟩

theorem launch (p : Start s t n i j d xs) (exit : HighEpilogue)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    match xs with
    | [] => ∃ u, ReplyDone s u [] ∧ CertWalk s u
    | b::tail => ∃ u, Branch s u (destination b) n i j d b tail ∧
        Changed t.external u.external (Marked s i) ∧ CertWalk s u := by
  obtain ⟨u,pu,diff,markAt,idx,cu⟩ := mark p
  obtain ⟨a,ha,ga,fa⟩ := x3349 (CertCursor.start (pu.site atomFound))
  obtain ⟨c,hc,gc⟩ := x334c ha
  rw [fa] at hc
  have pc := pu.later hc.toCursor (by intro r _; rw [gc,ga])
  cases xs with
  | nil =>
    rw [pu.cursor.eq,beq_self_eq_true] at pc
    exact Checked.reject pc.toInReply exit safe ((walk.join cu).join hc.cert)
  | cons b xs =>
    rw [beq_eq_false_iff_ne.mpr pu.cursor.neq] at pc
    obtain ⟨e,pe,de,saved,index,ce⟩ := storeNext p pc
      (by rw [hc.mem]; exact diff) (by rw [hc.mem]; exact markAt) (by rw [gc,ga,idx])
    obtain ⟨v,pv,mem,cv⟩ := fetch pe saved index
    exact ⟨v,pv,by rw [mem]; exact de,(((walk.join cu).join hc.cert).join ce).join cv⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.AtomWalk
