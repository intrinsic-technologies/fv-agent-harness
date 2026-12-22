import Harness.Proofs.HighProjectFrame
import Harness.Proofs.HighProjectLoopOps
import Harness.Proofs.ServiceObservableLibSet

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Projection (Spans Located Pins RootData Apart Slots)
open ToolsArgs (libSpill)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j k a pc : Nat} {x : Word}
  {raw bs : Bytes} {chunks : List Bytes}

variable {P : Nat → Prop} {c : Region} {n : Nat}
  {seen : List Bytes} {items : List Item} {tab : Table} {f : Fields.Index}
  {cnt : Nat} {total : BitVec 32}

structure Ready (s t : X86.State σ) (pc : Nat) (raw : Bytes) (tab : Table) (a : Nat)
    (chunks seen : List Bytes) : Prop extends toChecked : InReply s t pc 0 where
  data : RootData s t.external raw tab a chunks seen
  rows : gpr t 12 = values
  zero : dword t 15 = 0
  batch : Batch s t.external []

theorem Ready.later (p : Ready s t pc raw tab a chunks seen) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3)
    (rows : gpr u 12 = gpr t 12) (zero : gpr u 15 = gpr t 15) : Ready s u j raw tab a chunks seen :=
  ⟨p.toChecked.later q bp sp len,q.mem.symm ▸ p.data,rows.trans p.rows,
    by rw [dword,zero]; exact p.zero,q.mem.symm ▸ p.batch⟩

theorem Ready.store {val : BitVec n} (p : Ready s t pc raw tab a chunks seen)
    (q : InReply s u j 0) (w : Checked.PutBlock t u j x val)
    (ch : Changed t.external u.external P) (off : Apart s P)
    (stack : ∀ l, P l → (stackPtr s).toNat ≤ l+152) : Ready s u j raw tab a chunks seen := by
  have := p.args.depth
  have tbl : ∀ j, 0x1008a7744 ≤ j → j < 0x100de79a4 → ¬ P j := by
    intro l lo hi bad; have := stack l bad; omega
  exact ⟨q,p.data.move p.args ch off tbl,by rw [w.regs]; exact p.rows,
    by rw [dword,w.regs]; exact p.zero,p.batch.move p.args ch (fun j lo hi => tbl j (by omega) (by omega))
      (by intro l hl bad; have := stack l bad; unfold BatchArea at hl; omega)⟩

structure First (s t : X86.State σ) (raw : Bytes) (tab : Table) (a : Nat)
    (chunks seen : List Bytes) : Prop extends Ready s t 0x3987 raw tab a chunks seen where
  index : field32 t.external (frameAt s 48) (a+1)
  off : gpr t 0 = rowIndex a

variable [Separate σ]

theorem locateArray (p : Located s t raw tab a seen) (spans : Spans t.external tab raw chunks)
    (safe : SafeReturn (stackTop s)) (walk : CertWalk s t) :
    ∃ u, InReply s u 0x394d 0 ∧ RootData s u.external raw tab a chunks seen ∧
      gpr u 12 = values := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 112 (by decide)
  have := p.args.localNat 476 (by decide)
  have := p.args.localNat 120 (by decide)
  have := p.args.localNat 104 (by decide)
  have := p.args.localNat 64 (by decide)
  have := p.live
  have := p.pos
  have := p.table.bound
  obtain ⟨b,wb⟩ := x3936 (p.site rootFound) (p.localWrite 112 (by decide) (by decide))
  have q : InReply s t 0x3936 0 := ⟨p.toInReply,safe,walk⟩
  obtain ⟨pb,db,src⟩ := q.localPut 112 wb (by rw [p.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c,hc,gc⟩ := x393a (CertCursor.start (pb.site rootFound)) (pb.read 476 4 (by decide) (by decide))
  have arr : memLoad b.external (gpr b 5 + (-476#64)) 32 = BitVec.ofNat 32 a := by
    rw [pb.bp]
    exact (db.load (frameAt s 476) _ (by omega) (by unfold SpanAt; intros; omega)).trans p.array
  rw [arr,u32_widen (by omega)] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  obtain ⟨d,wd⟩ := x3940 (pc.site rootFound) (pc.localWrite 64 (by decide) (by decide))
  obtain ⟨pd,dd,root⟩ := pc.localPut 64 wd (by rw [pc.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  rw [hc.mem] at dd
  have delta : Changed t.external d.external
      (fun j => SpanAt (frameAt s 112) 8 j ∨ SpanAt (frameAt s 64) 8 j) :=
    (db.widen (fun _ h => .inl h)).trans (dd.widen (fun _ h => .inr h))
  have save : ∀ j, 0x1008a7744 ≤ j → j < 0x100de79a4 →
      ¬ (SpanAt (frameAt s 112) 8 j ∨ SpanAt (frameAt s 64) 8 j) := by
    unfold SpanAt; intros; omega
  have pins : Pins s d.external raw a := by
    refine ⟨(delta.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans p.out,
      (delta.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans p.count,
      (dd.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans (src.trans p.base),?_⟩
    rw [root,gc]; rfl
  have data : RootData s d.external raw tab a chunks seen := by
    have := p.table.top a p.pos p.live
    exact ⟨pins,p.table.move delta (fun j lo hi => save j (by omega) (by omega)),
      p.names.transport delta save,p.pos,p.live,
      fun items h => (spans a items h).transport (by omega) delta
        (fun j lo hi => save j (by omega) (by omega))⟩
  obtain ⟨e,he,ge,fe⟩ := x3944 (CertCursor.start (pd.site rootFound))
  obtain ⟨u,hu,gu⟩ := x3947 he
  have ne : gpr d 0 ≠ 0 := by
    rw [wd.regs,gc]
    change BitVec.ofNat 64 a ≠ 0
    rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ ≠ 0; omega
  rw [fe,beq_eq_false_iff_ne.mpr ne] at hu
  exact ⟨u,pd.later hu (by rw [gu,ge]) (by rw [gu,ge]) (by rw [gu,ge]),
    hu.mem.symm ▸ data,by rw [gu,ge,wd.regs,gc,wb.regs]; exact p.rows⟩

theorem enter (p : First s t raw tab a chunks seen) (ro : Constants s.external)
    (bound : a+1 < (tab.row a).next) :
    ∃ u, At s u 0x39a6 tab seen [] ∧ Slots s u.external raw tab a (a+1) 0 0 chunks := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 144 (by decide)
  have := p.args.localNat 48 (by decide)
  have := p.args.localNat 56 (by decide)
  have := p.args.localNat 72 (by decide)
  obtain ⟨b,hb,gb⟩ := x3987 (CertCursor.start (p.site rootFound))
  rw [p.rows,p.off] at gb
  obtain ⟨c,hc,gc⟩ := x398b hb
  have pc := p.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have off : gpr c 0 = cell a 4 := by
    rw [gc,gb]
    change values + (rowIndex a <<< (2 : Nat)) + 0#64 + 4 = _
    rw [BitVec.add_zero]; rfl
  obtain ⟨d,wd⟩ := x398f (pc.site rootFound) (pc.localWrite 144 (by decide) (by decide))
  obtain ⟨qd,dd,stop⟩ := pc.localPut 144 wd (by rw [pc.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  have pd := pc.store qd wd dd (by unfold Apart SpanAt; intros; omega)
    (by unfold SpanAt; intros; omega)
  rw [hc.mem] at dd
  rw [off] at stop
  obtain ⟨e,he,ge⟩ := x3996 (CertCursor.start (pd.site rootFound))
  rw [BitVec.xor_self] at ge
  have pe : Ready s e 0x3999 raw tab a chunks seen :=
    ⟨qd.later he (by rw [ge]; rfl) (by rw [ge]; rfl) (by rw [ge]; rfl),he.mem.symm ▸ pd.data,by rw [ge]; exact pd.rows,
      by rw [dword,ge]; rfl,he.mem.symm ▸ pd.batch⟩
  obtain ⟨f,wf⟩ := x3999 (pe.site rootFound) (pe.localWrite 56 (by decide) (by decide))
  obtain ⟨qf,df,len⟩ := pe.localPut 56 wf (by rw [pe.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  have pf := pe.store qf wf df (by unfold Apart SpanAt; intros; omega)
    (by unfold SpanAt; intros; omega)
  rw [he.mem] at df
  obtain ⟨g,hg,gg⟩ := x39a0 (CertCursor.start (pf.site rootFound))
  rw [BitVec.xor_self] at gg
  have pg := pf.later hg (by rw [gg]; rfl) (by rw [gg]; rfl) (by rw [gg]; rfl) (by rw [gg]; rfl) (by rw [gg]; rfl)
  obtain ⟨u,wu⟩ := x39a2 (pg.site itemFound) (pg.localWrite 72 (by decide) (by decide))
  obtain ⟨qu,du,cnt⟩ := pg.localPut 72 wu (by rw [pg.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  have pu := pg.store qu wu du (by unfold Apart SpanAt; intros; omega)
    (by unfold SpanAt; intros; omega)
  rw [hg.mem] at du
  have step : memLoad u.external (frameAt s 72) 64 = 0 := by rw [cnt,gg]; rfl
  have atStop := (df.load (frameAt s 144) 64 (by omega) (by unfold SpanAt; intros; omega)).trans stop
  have start := (dd.load (frameAt s 48) 32 (by omega) (by unfold SpanAt; intros; omega)).trans p.index
  have cur := (df.load (frameAt s 48) 32 (by omega) (by unfold SpanAt; intros; omega)).trans start
  refine ⟨u,⟨qu,pu.rows,pu.zero,pu.data.table,pu.data.names,pu.batch,ro⟩,pu.data.pins,
    pu.data.pos,pu.data.live,bound,
    (du.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans atStop,
    (du.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans cur,
    (du.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans len,step,?_⟩
  intro out ok
  have full := pu.data.spans out ok
  exact ⟨full,0,chunks,full,BitVec.zero_add _⟩

variable [StackModel σ]

theorem clearBatch (p : InReply s t 0x3961 0)
    (dest : gpr t 7 = frameAt s 480) (zero : gpr t 6 = 0) (sz : gpr t 2 = 168) :
    ∃ v, InReply s v 0x3966 0 ∧ field32 v.external (frameAt s 480) 0 ∧
      Changed t.external v.external (Projection.wipe s) ∧
      ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨u,w,step⟩ := x3961 (p.site rootFound) p.pushRoom
  have := p.args.room.2
  have := p.args.depth
  have := p.args.localNat 480 (by decide)
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have := room.push
  have d : Changed t.external (libSpill u) (Projection.wipe s) :=
    (init.widen (by unfold SpanAt Projection.wipe; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt Projection.wipe; intros; omega))
  have retaddr : stackTop u = pcAt 0x3966 := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  have dst : gpr u 7 = frameAt s 480 := (w.keep 7 (by decide)).trans dest
  have := congrArg BitVec.toNat dst
  let zs : Bytes := List.replicate 168 0
  have len : zs.length = 168 := List.length_replicate
  have out : Dest u zs.length := ⟨.inr (.inl (by omega)),by omega,.inr (by omega)⟩
  have layout := writeLayout room ok
    (by rw [retaddr]; exact Nat.lt_of_lt_of_le (by decide) p.wide) Ulib.memsetFound out
  obtain ⟨v,ret,walk⟩ := Transport.certMemsetRet ⟨w.ready,w.rip,p.wide,ok.code Ulib.memsetFound⟩ layout
    (by
      intro b member
      have eqb : b = 0 := (List.mem_replicate.mp member).2
      rw [eqb,octet,w.keep 6 (by decide),zero]; rfl)
    (by rw [w.keep 2 (by decide),sz,len]; rfl) (by omega) (by rw [retaddr]; decide)
  have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
    intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))
  have ch : Changed t.external v.external (Projection.wipe s) := by
    rw [ret.mem]
    exact d.trans ((prefixChange out _ (Nat.le_refl _)).widen (by unfold Projection.wipe SpanAt; intros; omega))
  refine ⟨v,⟨⟨ret.ready,ret.rip.trans retaddr,p.wide,
    (p.path.join (walk_one w.step)).join ret.path.path,p.args,
    p.delta.trans (ch.widen (by unfold ReplyLocal Projection.wipe; intros; omega)),
    (saved 5 (by decide)).trans p.bp,?_,by rw [dword,saved 3 (by decide)]; exact p.len,p.size⟩,
    p.safe,p.cert.join (.cons step (Transport.DecoderScope.ofLow ret.path walk))⟩,?_,ch,saved⟩
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]
  · have bytes : Resident v.external (frameAt s 480) zs := by
      rw [ret.mem,← dst]; exact fullBytes room ok out
    have lo : Resident v.external (frameAt s 480) (List.replicate 4 0) := by
      intro i hi
      rw [List.length_replicate] at hi
      have val := bytes i (by omega)
      simp only [zs,List.getElem_replicate] at val
      rw [List.getElem_replicate]
      exact val
    change Resident v.external (frameAt s 480) [0,0,0,0] at lo
    exact BitVec.eq_of_toNat_eq (resident32 lo)

theorem initBatch (p : InReply s t 0x394d 0) (data : RootData s t.external raw tab a chunks seen)
    (rows : gpr t 12 = values) : ∃ u, Ready s u 0x396e raw tab a chunks seen := by
  have := p.args.depth
  have := p.args.localNat 480 (by decide)
  have := p.args.localNat 476 (by decide)
  have := p.args.room.2
  obtain ⟨b,hb,gb⟩ := x394d (CertCursor.start (p.site rootFound))
  obtain ⟨c,hc,gc⟩ := x3954 hb
  obtain ⟨d,hd,gd⟩ := x3957 hc
  obtain ⟨e,he,ge⟩ := x395c hd
  obtain ⟨f,hf,gf⟩ := x395f he
  rw [BitVec.xor_self] at gf gc
  have pf := p.later hf (by rw [gf,ge,gd,gc,gb]; rfl)
    (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl)
  have dst : gpr f 13 = frameAt s 480 := by rw [gf,ge,gd,gc,gb,p.bp]; rfl
  obtain ⟨g,pg,empty,dg,save⟩ := clearBatch pf (by rw [← dst,gf,ge]; rfl)
    (by rw [gf]; rfl) (by rw [gf,ge,gd]; rfl)
  rw [hf.mem] at dg
  have loc : gpr g 13 + 4 = frameAt s 476 := by
    rw [save 13 (by decide),dst,frameAt,frameAt,BitVec.add_assoc]; rfl
  obtain ⟨u,wu⟩ := x3966 (pg.site rootFound) (by
    rw [loc]; exact pg.loaded.write (.inr (.inl (by omega))))
  obtain ⟨pu,du,len⟩ := pg.localPut 476 wu loc (by decide) (by decide) (by decide) (by decide)
  have delta := dg.trans (du.widen (by unfold SpanAt Projection.wipe; intros; omega))
  exact ⟨u,pu,data.move p.args delta (by unfold Apart Projection.wipe; intros; omega)
    (by unfold Projection.wipe; intros; omega),
    by rw [wu.regs,save 12 (by decide),gf,ge,gd,gc,gb]; exact rows,
    by rw [dword,wu.regs,save 15 (by decide),gf,ge,gd,gc]; rfl,
    ⟨by decide,by decide,(du.load _ _ (by omega) (by unfold SpanAt; intros; omega)).trans empty,
      len,.nil⟩⟩

theorem first (exit : HighEpilogue) (p : Ready s t 0x396e raw tab a chunks seen) :
    if a+1 < (tab.row a).next then ∃ u, First s u raw tab a chunks seen else Reject s := by
  have := p.args.depth
  have := p.args.localNat 48 (by decide)
  have := p.data.table.bound
  have := p.data.live
  have := p.data.table.top a p.data.pos p.data.live
  obtain ⟨b,hb,gb⟩ := x396e (CertCursor.start (p.site rootFound)) (p.read 64 8 (by decide) (by decide))
  have root : memLoad t.external (gpr t 5 + (-64#64)) 64 = BitVec.ofNat 64 a := by
    rw [p.bp]; exact p.data.pins.root
  rw [root] at gb
  obtain ⟨c,hc,gc⟩ := x3972 hb
  have val : gpr b 0 = BitVec.ofNat 64 a := by rw [gb]; rfl
  rw [val,show BitVec.ofNat 64 a + 0x1 = BitVec.ofNat 64 (a+1) from
    (BitVec.ofNat_add a 1).symm,u32_narrow,u32_widen (by omega)] at gc
  obtain ⟨d,hd,gd⟩ := x3975 hc
  have keep : gpr c 0 = BitVec.ofNat 64 a := by rw [gc]; exact val
  rw [keep,show (0 : Word) = 0#64 from rfl,rowAddress] at gd
  have pd := p.later hd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  have idx : dword d 1 = BitVec.ofNat 32 (a+1) := by rw [dword,gd,gc]; exact u32_narrow
  obtain ⟨e,we⟩ := x3979 (pd.site rootFound) (pd.localWrite 48 (by decide) (by decide))
  obtain ⟨qe,de,store⟩ := pd.localPut 48 we (by rw [pd.bp]; rfl) (by decide) (by decide) (by decide) (by decide)
  have pe := pd.store qe we de (by unfold Apart SpanAt; intros; omega)
    (by unfold SpanAt; intros; omega)
  have addr : gpr e 12 + (gpr e 0 <<< (2 : Nat)) + 4 = cell a 4 := by
    rw [pe.rows,we.regs,gd]; rfl
  obtain ⟨f,hf,gf,ff⟩ := x397c (CertCursor.start (pe.site rootFound)) (by
    rw [addr]; exact pe.loaded.read (cell_area (by omega) (by decide)))
  obtain ⟨u,hu,gu⟩ := x3981 hf
  have next := (pe.data.table.link a p.data.pos p.data.live).next
  unfold field32 at next
  have ireg : dword e 1 = BitVec.ofNat 32 (a+1) := by rw [dword,we.regs]; exact idx
  rw [ff,addr,ireg,next,u32_nat (by omega),u32_nat (by omega)] at hu
  split
  · next good =>
    rw [decide_eq_true good] at hu
    exact ⟨u,pe.later hu (by rw [gu,gf]) (by rw [gu,gf]) (by rw [gu,gf]) (by rw [gu,gf]) (by rw [gu,gf]),hu.mem.symm ▸ store.trans idx,by rw [gu,gf,we.regs,gd]; rfl⟩
  · next empty =>
    rw [decide_eq_false empty] at hu
    exact Checked.rejectProjection exit (qe.later hu (by rw [gu,gf]) (by rw [gu,gf]) (by rw [gu,gf])) (by rw [dword,gu,gf]; exact pe.zero)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
