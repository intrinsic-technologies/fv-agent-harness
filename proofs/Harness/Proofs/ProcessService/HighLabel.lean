import Harness.Proofs.ProcessService.HighLabelSpec
import Harness.Proofs.ProcessService.HighLabelOps
import Harness.Proofs.ProcessService.HighLabelLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
namespace Label
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP libSpill)
open Transport
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j : Nat} {x : Word} {bs : Bytes} {opt : Option Bytes}

structure Frame (s t : X86.State σ) (pc : Nat) : Prop extends Decode.LabelAt s t pc where
  safe : SafeReturn (stackTop s)
  cert : CertWalk s t

theorem Frame.later (p : Frame s t i) (q : CertCursor labelCode t u j)
    (sp : gpr u 4 = gpr t 4)
    (r12 : gpr u 12 = gpr t 12) (r13 : gpr u 13 = gpr t 13)
    (r14 : gpr u 14 = gpr t 14) (r15 : gpr u 15 = gpr t 15) :
    Frame s u j :=
  ⟨p.toLabelAt.later q.toCursor sp r12 r13 r14 r15,p.safe,p.cert.join q.cert⟩

variable [StackModel σ]

theorem labelReturn (p : Frame s t 0x4725) (val : gpr t 0 = x) :
    ∃ u, LabelDone s u x ∧ CertWalk s u := by
  have := p.args.room.sp 1 (by decide)
  have := p.args.room.sp 2 (by decide)
  obtain ⟨lo,hi⟩ := p.args.room
  obtain ⟨a,ha,ga⟩ := x4725 (CertCursor.start p.toSite)
  have sp : stackPtr a = slotSP s 2 := by
    change gpr a 4 = _
    rw [ga]
    change stackPtr t + 8 = _
    rw [p.sp,slotSP,BitVec.sub_add_cancel]
  have live : Loaded a.external := ha.mem.symm ▸ p.loaded
  have rda : DataReadable a (stackPtr a) 8 := by
    rw [sp]; exact live.read (.inr (.inl (by omega)))
  obtain ⟨b,rb,ib,wb⟩ := ha.toSite.popReg rda 0x472a 3 1
    (pop_r64_effect_step_data 0x100004729 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100004729 0x5b (by decide)) rfl rfl rfl
  have edgeb := certRecord ha.toSite
    (pop_r64_effect_step_data 0x100004729 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100004729 0x5b (by decide))
    ⟨ha.toSite.rip,rda⟩ rfl rfl wb.step (by rw [ib]; decide)
  have sb : stackPtr b = slotSP s 1 := by rw [wb.rsp,sp,slotSP]; exact BitVec.sub_add_cancel _ _
  have lb : Loaded b.external := wb.mem.symm ▸ live
  have pb : Binary.Site labelCode b 0x472a := ⟨rb,ib,p.wide,lb.code labelFound⟩
  have rdb : DataReadable b (stackPtr b) 8 := by
    rw [sb]; exact lb.read (.inr (.inl (by omega)))
  obtain ⟨c,rc,ic,wc⟩ := pb.popReg rdb 0x472b 5 1
    (pop_r64_effect_step_data 0x10000472a 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000472a 0x5d (by decide)) rfl rfl rfl
  have edgec := certRecord pb
    (pop_r64_effect_step_data 0x10000472a 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000472a 0x5d (by decide))
    ⟨pb.rip,rdb⟩ rfl rfl wc.step (by rw [ic]; decide)
  have sc : stackPtr c = stackPtr s := by rw [wc.rsp,sb,slotSP]; exact BitVec.sub_add_cancel _ _
  have lc : Loaded c.external := wc.mem.symm ▸ lb
  have pc : Binary.Site labelCode c 0x472b := ⟨rc,ic,p.wide,lc.code labelFound⟩
  have target : stackTop c = stackTop s := by
    change memLoad c.external (stackPtr c) 64 = _
    rw [sc,wc.mem,wb.mem,ha.mem,p.delta.load _ _ (by omega) (by unfold Spills; intros; omega)]
    rfl
  have rdc : DataReadable c (stackPtr c) 8 := by
    rw [sc]; exact lc.read (.inr (.inl (by omega)))
  have limit : (stackTop c).toNat < memoryLimit σ := by rw [target]; exact p.args.target
  obtain ⟨u,r⟩ := ret pc rdc limit rfl rfl
  have back := certRecord pc (ret_effect_step_data (pcAt 0x472b)) (ret_effect_exact_data (pcAt 0x472b))
    ⟨⟨ic,rdc⟩,limit⟩ rfl rfl r.step (by rw [r.rip,target]; exact p.safe.edge _)
  have cert := (p.cert.join ha.cert).join (.cons edgeb (.cons edgec (.one back)))
  have endMem := r.mem.trans (wc.mem.trans (wb.mem.trans ha.mem))
  refine ⟨u,⟨⟨cert.forget,r.rip.trans target,r.ready,by rw [r.rsp,sc],rfl,?_,?_⟩,
    endMem.symm ▸ p.delta⟩,cert⟩
  · intro j hj
    have all : ∀ j ∈ preserved, j ≠ 4 ∧ (j = 3 ∨ j = 5 ∨ j ∈ ([12,13,14,15] : List Reg)) := by decide
    obtain ⟨ne,cases⟩ := all j hj
    rw [r.keep j (by simpa using ne)]
    rcases cases with rfl|rfl|other
    · rw [wc.keep 3 (by decide),wb.set]
      change memLoad a.external (stackPtr a) 64 = _
      rw [sp,ha.mem,p.bx]
    · rw [wc.set]
      change memLoad b.external (stackPtr b) 64 = _
      rw [sb,wb.mem,ha.mem,p.bp]
    · have ok : ∀ j ∈ ([12,13,14,15] : List Reg), j ≠ 3 ∧ j ≠ 5 := by decide
      obtain ⟨n3,n5⟩ := ok j other
      rw [wc.keep j (by simp; exact ⟨ne,n5⟩),wb.keep j (by simp; exact ⟨ne,n3⟩),ga,setReg,
        ite_eq_right ne,p.keep j other]
  · rw [r.keep 0 (by decide),wc.keep 0 (by decide),wb.keep 0 (by decide),ga]; exact val

theorem labelEnter [Separate σ] (h : Binary.Site labelCode s 0x46de) (args : CalleeArgs s)
    (safe : SafeReturn (stackTop s)) :
    ∃ t, Frame s t 0x46e4 ∧ ∀ j, j ≠ 4 → j ≠ 5 → gpr t j = gpr s j := by
  obtain ⟨lo,hi⟩ := args.room
  have := args.room.sp 1 (by decide)
  have := args.room.sp 2 (by decide)
  have := args.room.sp 3 (by decide)
  have ptr : pushAddr s = slotSP s 1 := rfl
  obtain ⟨a,wa,edgea⟩ := x46de h (by rw [ptr]; exact args.loaded.write (.inr (.inl (by omega))))
  have da : Changed s.external a.external (SpanAt (slotSP s 1) 8) := by
    rw [wa.mem,ptr]; exact change _ _ _ (by omega)
  have pa : Binary.Site labelCode a 0x46df :=
    ⟨wa.ready,wa.rip,h.wide,(da.live args.loaded).code labelFound⟩
  obtain ⟨b,hb,gb⟩ := x46df (CertCursor.start pa)
  have live : Loaded b.external := hb.mem.symm ▸ da.live args.loaded
  have atB : pushAddr b = slotSP s 2 := by
    have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
    rw [pushAddr,sp,wa.sp,ptr]; rfl
  obtain ⟨c,wc,edgec⟩ := x46e2 hb.toSite (by rw [atB]; exact live.write (.inr (.inl (by omega))))
  have dc : Changed b.external c.external (SpanAt (slotSP s 2) 8) := by
    rw [wc.mem,atB]; exact change _ _ _ (by omega)
  have lc := dc.live live
  have pc : Binary.Site labelCode c 0x46e3 := ⟨wc.ready,wc.rip,h.wide,lc.code labelFound⟩
  have atC : pushAddr c = slotSP s 3 := by rw [pushAddr,wc.sp,atB]; rfl
  obtain ⟨u,wu,edgeu⟩ := x46e3 pc (by rw [atC]; exact lc.write (.inr (.inl (by omega))))
  have du : Changed c.external u.external (SpanAt (slotSP s 3) 8) := by
    rw [wu.mem,atC]; exact change _ _ _ (by omega)
  have same (j : Reg) (n4 : j ≠ 4) (n5 : j ≠ 5) : gpr u j = gpr s j := by
    rw [wu.keep j (by simpa using n4),wc.keep j (by simpa using n4),
      gb,setReg,ite_eq_right n5,wa.keep j (by simpa using n4)]
  have keep : ∀ r ∈ ([12,13,14,15] : List Reg), r ≠ 4 ∧ r ≠ 5 := by decide
  have cert := CertWalk.cons edgea (hb.cert.join (.cons edgec (.one edgeu)))
  refine ⟨u,⟨⟨⟨wu.ready,wu.rip,h.wide,(du.live lc).code labelFound⟩,args,cert.forget,
    ?_,?_,?_,wu.sp.trans atC,fun r hr => same r (keep r hr).1 (keep r hr).2⟩,safe,cert⟩,same⟩
  · rw [hb.mem] at dc
    exact ((da.widen (by unfold SpanAt Spills; intros; omega)).trans
      (dc.widen (by unfold SpanAt Spills; intros; omega))).trans
      (du.widen (by unfold SpanAt Spills; intros; omega))
  · rw [du.load _ _ (by omega) (by unfold SpanAt; intros; omega),
      dc.load _ _ (by omega) (by unfold SpanAt; intros; omega),hb.mem,← ptr,wa.slot]
  · rw [du.load _ _ (by omega) (by unfold SpanAt; intros; omega),← atB,wc.slot,gb]
    exact wa.keep 3 (by decide)

variable [Separate σ]

theorem Frame.readLength (p : Frame s t i) (w : Pushed t u 0xc8 (pcAt j))
    (edge : CertStep t u) (safe : SafeReturn (pcAt j))
    (target : (pcAt j).toNat < memoryLimit σ) (input : CText t.external (gpr t 7) bs) :
    ∃ v, Frame s v j ∧
      gpr v 0 = BitVec.ofNat 64 bs.length ∧ ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨low,high⟩ := p.args.room
  have eqSp : (stackPtr t).toNat = (stackPtr s).toNat - 24 := by rw [p.sp,p.args.room.sp 3 (by decide)]
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have := room.push
  have d : Changed t.external (libSpill u) (Spills s 5) :=
    (init.widen (by unfold SpanAt Spills; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt Spills; intros; omega))
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨v,ret,path,saved⟩ := pushedLength w edge safe p.wide target input room ok d
    (by unfold Spills; intros; omega)
  have cert := p.cert.join path
  have ch : Changed t.external v.external (Spills s 5) := ret.mem.symm ▸ d
  have := p.args.room.sp 1 (by decide)
  have := p.args.room.sp 2 (by decide)
  refine ⟨v,⟨⟨⟨ret.ready,ret.rip.trans retaddr,p.wide,(ch.live p.loaded).code labelFound⟩,
    p.args,cert.forget,p.delta.trans ch,?_,?_,?_,?_⟩,p.safe,cert⟩,ret.value,saved⟩
  · rw [ret.mem,(spill room).load _ _ (by omega) (by unfold SpanAt; intros; omega),init.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.bp]
  · rw [ret.mem,(spill room).load _ _ (by omega) (by unfold SpanAt; intros; omega),init.load _ _ (by omega) (by unfold SpanAt; intros; omega),p.bx]
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]
  · intro r hr
    have incl : ∀ r ∈ ([12,13,14,15] : List Reg), r ∈ preserved := by decide
    exact (saved r (incl r hr)).trans (p.keep r hr)

theorem labelLength (p : Frame s t 0x4710) (src : CText t.external (gpr t 7 + gpr t 1) bs)
    (cap : dword t 3 = dword s 6) :
    ∃ u, LabelDone s u (if bs.length ≤ (dword s 6).toNat then 1 else 0) ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x4710 (CertCursor.start p.toSite)
  have pa := p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
    (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have room : Room a := by
    have := p.args.room.1
    have := p.args.room.2
    rw [Room,pa.sp,p.args.room.sp 3 (by decide)]
    omega
  have := room.push
  obtain ⟨b,w,edge⟩ := x4713 pa.toSite (pa.loaded.write (.inr (.inl (by unfold Room at room; omega))))
  obtain ⟨c,pc,len,keep⟩ := pa.readLength (bs := bs) w edge (by decide)
    (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [ha.mem,ga]; exact src)
  obtain ⟨d,hd,gd⟩ := x4718 (CertCursor.start pc.toSite)
  obtain ⟨e,he,ge⟩ := x471b hd
  have ebx : dword d 3 = dword s 6 := by rw [dword,gd]; change (gpr c 3).setWidth 32 = _; rw [keep 3 (by decide),ga]; exact cap
  rw [ebx] at ge
  obtain ⟨f,hf,gf⟩ := x471d he
  rw [BitVec.xor_self] at gf
  obtain ⟨g,hg,gg,fg⟩ := x471f hf
  obtain ⟨r,hr,gr⟩ := x4722 hg
  have pr := pc.later hr (by rw [gr,gg,gf,ge,gd]; rfl) (by rw [gr,gg,gf,ge,gd]; rfl)
    (by rw [gr,gg,gf,ge,gd]; rfl) (by rw [gr,gg,gf,ge,gd]; rfl) (by rw [gr,gg,gf,ge,gd]; rfl)
  have a1 : gpr f 1 = BitVec.ofNat 64 bs.length := by rw [gf,ge,gd,len]; rfl
  have a2 : gpr f 2 = (dword s 6).setWidth 64 := by rw [gf,ge]; rfl
  have bound := src.hi
  rw [fg,a1,a2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := (dword s 6).isLt; omega)] at gr
  apply labelReturn pr
  rw [gr,gg,gf]
  by_cases hl : bs.length ≤ (dword s 6).toNat
  · rw [decide_eq_true hl,ite_eq_left hl]; change mergeGPR 8 1 0 = 1; decide
  · rw [decide_eq_false hl,ite_eq_right hl]; change mergeGPR 8 0 0 = 0; decide

theorem labelString (p : Frame s t 0x46fb)
    (str : StringRow s.external i bs) (idx : gpr t 1 = rowIndex i) (base : gpr t 6 = values)
    (cap : dword t 3 = dword s 6) (flag : dword t 2 = dword s 2) (zero : gpr t 0 = 0) :
    ∃ u, LabelDone s u (labelValue (some bs) (dword s 6).toNat (dword s 2)) ∧ CertWalk s u := by
  have ea : gpr t 6 + (gpr t 1 <<< (2 : Nat)) + 12 = cell i 12 := by rw [base,idx]; rfl
  have := p.args.room.1
  obtain ⟨l,hl,field,text⟩ := (str.transport p.delta (by unfold Spills; intros; omega)).source
  obtain ⟨a,ha,ga⟩ := x46fb (CertCursor.start p.toSite) (p.loaded.read (ea.symm ▸ cell_area str.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x46ff ha
  obtain ⟨c,hc,gc,fc⟩ := x4706 hb
  obtain ⟨d,hd,gd⟩ := x4708 hc
  have edx : dword b 2 = dword s 2 := by rw [dword,gb,ga]; exact flag
  rw [fc,edx] at hd
  have pd := p.later hd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have ebx : dword d 3 = dword s 6 := by rw [dword,gd,gc,gb,ga]; exact cap
  have src : gpr d 7 + gpr d 1 = bump decoded l := by rw [gd,gc,gb,ga]; rfl
  simp only [labelValue]
  by_cases allow : dword s 2 = 0
  · rw [allow,beq_self_eq_true] at pd
    have := text.lo
    have := text.hi
    have loc : gpr d 1 + (gpr d 7 <<< (0 : Nat)) + 0 = bump decoded l := by
      rw [BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,BitVec.add_comm,src]
    obtain ⟨e,he,ge,fe⟩ := x470a (CertCursor.start pd.toSite)
      (by rw [loc]; exact pd.loaded.read (.inr (.inr (.inl (by omega)))))
    obtain ⟨f,hf,gf⟩ := x470e he
    rw [fe,loc,hd.mem] at hf
    have pf := pd.later hf (by rw [gf,ge]) (by rw [gf,ge])
      (by rw [gf,ge]) (by rw [gf,ge]) (by rw [gf,ge])
    by_cases empty : bs = []
    · rw [text.first.mpr empty,beq_self_eq_true] at pf
      simp only [allow,empty,ne_eq,not_true_eq_false,or_self,ite_false]
      exact labelReturn pf (by rw [gf,ge,gd,gc,gb,ga]; exact zero)
    rw [beq_eq_false_iff_ne.mpr (fun hz => empty (text.first.mp hz))] at pf
    simp only [ne_eq,empty,not_false_eq_true,or_true,ite_true]
    exact labelLength pf (by rw [hf.mem,hd.mem,gf,ge,src]; exact text)
      (by rw [dword,gf,ge]; exact ebx)
  · rw [beq_eq_false_iff_ne.mpr allow] at pd
    simp only [ne_eq,allow,not_false_eq_true,true_or,ite_true]
    exact labelLength pd (by rw [hd.mem,src]; exact text) ebx

theorem run (site : Binary.Site labelCode s 0x46de) (args : CalleeArgs s)
    (arg : dword s 7 = BitVec.ofNat 32 i) (small : i ≤ 65536) (lookup : MaybeString s.external i opt)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, LabelDone s u (labelValue opt (dword s 6).toNat (dword s 2)) ∧ CertWalk s u := by
  obtain ⟨t,p,keep⟩ := labelEnter site args safe
  obtain ⟨a,ha,ga⟩ := x46e4 (CertCursor.start p.toSite)
  obtain ⟨b,hb,gb⟩ := x46e6 ha
  have val : dword a 7 = BitVec.ofNat 32 i := by
    rw [dword,ga]; change (gpr t 7).setWidth 32 = _
    rw [keep 7 (by decide) (by decide)]; exact arg
  rw [val,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := x46e8 hb
  have i0 : gpr b 0 = BitVec.ofNat 64 i := by rw [gb]; rfl
  rw [i0,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  obtain ⟨d,hd,gd⟩ := x46ec hc
  obtain ⟨e,he,ge⟩ := x46f3 hd
  rw [BitVec.xor_self] at ge
  have pe := p.later he (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
    (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  have idx : gpr e 1 = rowIndex i := by rw [ge,gd,gc]; rfl
  have base : gpr e 6 = values := by rw [ge,gd]; rfl
  have ea : gpr e 6 + (gpr e 1 <<< (2 : Nat)) + 0 = cell i 0 := by rw [base,idx]; rfl
  obtain ⟨f,hf,gf,ff⟩ := x46f5 (CertCursor.start pe.toSite) (pe.loaded.read (ea.symm ▸ cell_area small (by decide)))
  obtain ⟨g,hg,gg⟩ := x46f9 hf
  have := cell_nat small (k := 0) (by decide)
  have := args.room.1
  rw [ff,ea,pe.delta.load _ _ (by omega) (by unfold Spills; intros; omega)] at hg
  have pg := pe.later hg (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf]) (by rw [gg,gf])
  have zero : gpr g 0 = 0 := by rw [gg,gf,ge]; rfl
  cases lookup with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pg
    exact labelReturn pg zero
  | string kind str =>
    rw [show memLoad _ _ 32 = 3 from kind,beq_self_eq_true] at pg
    have cap : dword g 3 = dword s 6 := by
      rw [dword,gg,gf,ge,gd,gc,gb,ga]
      change ((dword t 6).setWidth 64).setWidth 32 = _
      rw [low32,dword,keep 6 (by decide) (by decide)]; rfl
    have flag : dword g 2 = dword s 2 := by
      rw [dword,gg,gf,ge,gd,gc,gb,ga]
      change (gpr t 2).setWidth 32 = _
      rw [keep 2 (by decide) (by decide)]; rfl
    exact labelString pg str (by rw [gg,gf,idx]) (by rw [gg,gf,base]) cap flag zero

end Label

theorem highLabel : HighLabel := by
  intro σ pm bind tr ev mm dm sep sm s i opt site args arg small lookup safe
  exact Label.run site args arg small lookup safe

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
