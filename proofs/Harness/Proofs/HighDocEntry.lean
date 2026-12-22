import Harness.Proofs.HighDocOps
import Harness.Proofs.HighDocSpaces

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk)
open Doc
section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {raw xs : Bytes} {n i j : Nat}

open _root_.JobChannel.Harness.Tools (ws)

variable [Separate σ]

theorem beginDocument (p : DocumentStart s t raw) (walk : CertWalk s t) :
    ∃ u, Doc.Begin s u raw.length 1 0 0 raw ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := DocSteps.x3173 (CertCursor.start (p.site docInitFound))
  have pa := p.toInReply.later ha.toCursor (by rw [ga]; rfl) (by rw [ga]; rfl)
    (by rw [ga]; rfl)
  have ea : gpr a 0 + 0 = frameAt s 96 := by rw [ga,p.bp]; exact BitVec.add_zero _
  obtain ⟨b,wb⟩ := DocSteps.x3177 (pa.site docInitFound) (wrSlot pa ea (by decide) (by decide))
  obtain ⟨pb,base⟩ := saveOne pa wb.toPutBlock ea (by decide) (by decide)
  rw [ga] at base
  have eb : gpr b 0 + 0x8 = frameAt s 88 := by rw [wb.regs,ga,p.bp]; exact curEight _
  obtain ⟨c,wc⟩ := DocSteps.x317a (pb.site docInitFound)
    (pb.wr eb (by decide) (by decide))
  obtain ⟨pc,ptr⟩ := saveOne pb.toInReply wc.toPutBlock eb (by decide) (by decide)
  rw [wb.regs,ga] at ptr
  obtain ⟨d,hd,gd⟩ := DocSteps.x317e (CertCursor.start (pc.site docInitFound))
  have pd := pc.later hd.toCursor (by rw [gd]; rfl) (by rw [gd]; rfl)
    (by rw [gd]; rfl)
  have ed : gpr d 0 + 0x10 = frameAt s 80 := by rw [gd,wc.regs,wb.regs,ga,p.bp]; exact curEnd _
  obtain ⟨e,we⟩ := DocSteps.x3182 (pd.site docInitFound)
    (pd.wr ed (by decide) (by decide))
  obtain ⟨pe,last⟩ := saveOne pd.toInReply we.toPutBlock ed (by decide) (by decide)
  have endPtr : gpr d 9 = rawAt raw.length := by
    rw [gd,wc.regs,wb.regs,ga]
    change gpr t 14 + (gpr t 11 <<< (0 : Nat)) + 0#64 = _
    rw [p.base,p.sizeReg,BitVec.shiftLeft_zero,BitVec.add_zero]; rfl
  rw [endPtr] at last
  obtain ⟨f,hf,gf⟩ := DocSteps.x3186 (CertCursor.start (pe.site docInitFound))
  rw [BitVec.xor_self] at gf
  have pf := pe.later hf.toCursor (by rw [gf]; rfl) (by rw [gf]; rfl)
    (by rw [gf]; rfl)
  obtain ⟨g,wg⟩ := DocSteps.x3188 (pf.site docInitFound)
    (pf.wr (pf.address 72) (by decide) (by decide))
  obtain ⟨pg,dep⟩ := saveOne pf.toInReply wg.toPutBlock (pf.address 72) (by decide) (by decide)
  rw [gf] at dep
  obtain ⟨h,hh,gh⟩ := DocSteps.x318c (CertCursor.start (pg.site docInitFound))
  have ph := pg.later hh.toCursor (by rw [gh]; rfl) (by rw [gh]; rfl)
    (by rw [gh]; rfl)
  obtain ⟨l,wl⟩ := DocSteps.x3191 (ph.site docInitFound)
    (ph.wr (ph.address 48) (by decide) (by decide))
  obtain ⟨pl,row⟩ := saveOne ph.toInReply wl.toPutBlock (ph.address 48) (by decide) (by decide)
  rw [gh] at row
  obtain ⟨q,hq,gq⟩ := DocSteps.x3195 (CertCursor.start (pl.site docInitFound))
  obtain ⟨u,hu,gu⟩ := DocSteps.x319c hq
  have pu := pl.later hu.toCursor (by rw [gu,gq]; rfl) (by rw [gu,gq]; rfl)
    (by rw [gu,gq]; rfl)
  have wb' := pb.diff
  have we' := pe.diff
  have wg' := pg.diff
  have wl' := pl.diff
  rw [ha.mem] at wb'
  rw [hd.mem] at we'
  rw [hf.mem] at wg'
  rw [hh.mem] at wl'
  have reset := keepReset p.args p.reset wb' (by decide)
  have reset := keepReset p.args reset pc.diff (by decide)
  have reset := keepReset p.args reset we' (by decide)
  have reset := keepReset p.args reset wg' (by decide)
  have reset := keepReset p.args reset wl' (by decide)
  have baseL : memLoad l.external (frameAt s 96) 64 = gpr t 14 := by
    rw [untouched (k := 96) p.args wl' (by decide) (by decide) (by decide),
      untouched (k := 96) p.args wg' (by decide) (by decide) (by decide),
      untouched (k := 96) p.args we' (by decide) (by decide) (by decide),
      untouched (k := 96) p.args pc.diff (by decide) (by decide) (by decide)]; exact base
  have ptrL : memLoad l.external (frameAt s 88) 64 = gpr t 14 := by
    rw [untouched (k := 88) p.args wl' (by decide) (by decide) (by decide),
      untouched (k := 88) p.args wg' (by decide) (by decide) (by decide),
      untouched (k := 88) p.args we' (by decide) (by decide) (by decide)]; exact ptr
  have lastL : memLoad l.external (frameAt s 80) 64 = rawAt raw.length := by
    rw [untouched (k := 80) p.args wl' (by decide) (by decide) (by decide),
      untouched (k := 80) p.args wg' (by decide) (by decide) (by decide)]; exact last
  have depL : memLoad l.external (frameAt s 72) 64 = 0 := by
    rw [untouched (k := 72) p.args wl' (by decide) (by decide) (by decide)]; exact dep
  have regs : Doc.Flags u raw.length := by
    constructor <;> rw [gu,gq,wl.regs,gh,wg.regs,gf,we.regs,gd,wc.regs,wb.regs,ga]
    · rfl
    · exact p.base
    · exact p.model
    · exact p.out
    · exact p.sizeReg
  have cursor : Doc.Scan s u 0 raw := by
    refine ⟨by rw [Nat.zero_add]; exact p.input.bound,?_,?_,?_,?_⟩
    · exact (pu.rawBytes p.input.source p.input.bound).2
    · rw [gu,gq,wl.regs,gh,wg.regs,gf,we.regs,gd,wc.regs,wb.regs,ga]; exact p.base
    · rw [gu,gq,wl.regs,gh,wg.regs,gf,we.regs,Nat.zero_add]; exact endPtr
    · rw [hu.mem]; exact ptrL.trans p.base
  have toC := ((walk.join ha.cert).join (.one wb.cert)).join (.one wc.cert)
  have toG := (((toC.join hd.cert).join (.one we.cert)).join hf.cert).join (.one wg.cert)
  have toU := ((toG.join hh.cert).join (.one wl.cert)).join hu.cert
  refine ⟨u,⟨⟨pu.toInReply,regs,cursor,Nat.zero_add _⟩,?_,?_,?_,by decide,by decide,by decide⟩,toU⟩
  · rw [hu.mem]; exact ⟨reset,baseL.trans p.base,lastL⟩
  · rw [hu.mem]; exact row
  · rw [hu.mem]; exact depL

variable {depth : Nat}

theorem prepare [StackModel σ] (ro : Constants s.external) (p : Doc.Begin s t n i j depth xs)
    (walk : CertWalk s t) :
    ∃ u, Doc.Core s u 0x31cd n (skip j xs) (ws xs) ∧
      Changed t.external u.external (Moved s) ∧ gpr u 7 = BitVec.ofNat 64 depth ∧ CertWalk s u := by
  obtain ⟨a,ha,ga,fa⟩ := DocSteps.x319f (CertCursor.start (p.site docInitFound))
  obtain ⟨c,hc,gc⟩ := DocSteps.x31a2 ha
  rw [fa] at hc
  have pc := p.toCore.later hc.toCursor (by intro r _; rw [gc,ga])
  have load : memLoad c.external (gpr c 5 + (-72#64)) 64 = BitVec.ofNat 64 depth := by
    rw [pc.bp,hc.mem]; exact p.dep
  cases xs with
  | nil =>
    rw [p.cursor.eq,decide_eq_false (Nat.lt_irrefl _)] at pc
    obtain ⟨d,hd,gd⟩ := DocSteps.x31c9 (CertCursor.start (pc.site docInitFound)) (pc.read 72 8 (by decide) (by decide))
    rw [load] at gd
    have pd := pc.later hd.toCursor (by intro r hr; rcases hr with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gd] <;> rfl)
    rw [show skip j [] = j by simp [skip,ws]]
    exact ⟨d,pd,by rw [hd.mem,hc.mem]; exact Changed.refl,by rw [gd]; rfl,
      (walk.join hc.cert).join hd.cert⟩
  | cons b xs =>
    rw [decide_eq_true p.cursor.less] at pc
    obtain ⟨d,hd,gd⟩ := DocSteps.x31a4 (CertCursor.start (pc.site docInitFound)) (pc.read 72 8 (by decide) (by decide))
    rw [load] at gd
    have pd := pc.later hd.toCursor (by intro r hr; rcases hr with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gd] <;> rfl)
    obtain ⟨u,q,wu⟩ := Checked.skipInit ro pd.toInReply pd.cursor ((walk.join hc.cert).join hd.cert)
    have diff := q.diff
    rw [hd.mem,hc.mem] at diff
    exact ⟨u,q.core pd.regs pd.lenRaw,diff,
      by rw [q.stable 7 (by decide) (by decide) (by decide),gd]; rfl,wu⟩

variable {d kind : Nat}

theorem noParent (p : Doc.Core s t 0x31cd n j xs) (dep : gpr t 7 = 0)
    (walk : CertWalk s t) :
    ∃ u, Doc.Core s u 0x3335 n j xs ∧ u.external = t.external ∧ CertWalk s u := by
  obtain ⟨a,ha,ga,fa⟩ := DocSteps.x31cd (CertCursor.start (p.site docInitFound))
  obtain ⟨c,hc,gc⟩ := DocSteps.x31cf ha
  rw [fa,dword,dep] at hc
  exact ⟨c,p.later hc.toCursor (by intro r _; rw [gc,ga]),hc.mem,walk.join hc.cert⟩

theorem parent (p : Doc.Core s t 0x31cd n j xs)
    (dep : gpr t 7 = BitVec.ofNat 64 (d+1)) (le : d < 64)
    (top : field32 t.external (nest s d) i) (bound : i ≤ 65536)
    (tag : field32 t.external (cell i 0) kind) (small : kind < 32)
    (walk : CertWalk s t) :
    ∃ u, Doc.Core s u (if kind = 1 then 0x31ef else 0x3335) n j xs ∧
      gpr u 12 = BitVec.ofNat 64 i ∧ u.external = t.external ∧ CertWalk s u := by
  obtain ⟨a,ha,ga,fa⟩ := DocSteps.x31cd (CertCursor.start (p.site docInitFound))
  obtain ⟨c,hc,gc⟩ := DocSteps.x31cf ha
  have nz : BitVec.ofNat 32 (d+1) ≠ 0 := by
    rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]
    exact Nat.succ_ne_zero _
  rw [fa,dword,dep,u32_narrow,beq_eq_false_iff_ne.mpr nz] at hc
  obtain ⟨e,he,ge⟩ := DocSteps.x31d5 hc
  rw [gc,ga,dep,BitVec.ofNat_add,← BitVec.sub_eq_add_neg,BitVec.add_sub_cancel,
    u32_narrow,u32_widen (by omega)] at ge
  have pe := p.later he.toCursor (by intro r hr; rcases hr with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [ge] <;> rfl)
  have addr : gpr e 5 + (gpr e 2 <<< (2 : Nat)) + (-480#64) = nest s d := by
    rw [pe.bp,ge]; rfl
  obtain ⟨f,hf,gf⟩ := DocSteps.x31d8 he (by rw [addr]; exact pe.loaded.read (nestArea p.args le))
  rw [addr,he.mem,show memLoad _ _ 32 = _ from top,u32_widen (by omega)] at gf
  obtain ⟨g,hg,gg⟩ := DocSteps.x31e0 hf
  have pg := p.later hg.toCursor (by intro r hr; rcases hr with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gg,gf,ge] <;> rfl)
  have cell0 : gpr g 10 + (gpr g 2 <<< (2 : Nat)) + 0 = cell i 0 := by
    have idx : gpr g 2 = rowIndex i := by rw [gg,gf]; exact rowAddress _
    rw [pg.regs.rows,idx]; rfl
  obtain ⟨h,hh,gh,fh⟩ := DocSteps.x31e4 hg (by rw [cell0]; exact pg.loaded.read (cell_area bound (by decide)))
  obtain ⟨u,hu,gu⟩ := DocSteps.x31e9 hh
  rw [fh,cell0,hg.mem,show memLoad _ _ 32 = _ from tag,
    show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,Fields.beq32 (by omega) (by decide)] at hu
  have pu := p.later hu.toCursor (by intro r hr; rcases hr with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,gh,gg,gf,ge] <;> rfl)
  refine ⟨u,?_,by rw [gu,gh,gg,gf]; rfl,hu.mem,walk.join hu.cert⟩
  split
  · next eq => rw [eq] at pu; exact pu
  · next ne => rw [beq_eq_false_iff_ne.mpr ne] at pu; exact pu

end

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
