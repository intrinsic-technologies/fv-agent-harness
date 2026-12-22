import Harness.Proofs.ProcessService.HighLabelGuard
import Harness.Proofs.ProcessService.HighLabelLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Insert
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (libSpill)
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  [Separate σ] [StackModel σ]
  {s t u ancestor : X86.State σ} {i j num size tag id data : Nat} {bs xs ys : Bytes}

theorem readLength (p : AddAt s t ancestor i tag id data) (w : Pushed t u 0xc8 (pcAt j))
    (edge : CertStep t u) (safe : SafeReturn (pcAt j))
    (target : (pcAt j).toNat < memoryLimit σ) (input : CText t.external (gpr t 7) bs) :
    ∃ v, AddAt s v ancestor j tag id data ∧ gpr v 0 = BitVec.ofNat 64 bs.length ∧
      (∀ r ∈ preserved, gpr v r = gpr t r) ∧ CertWalk t v := by
  obtain ⟨low,high⟩ := p.args.room
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have := room.push
  have d : Changed t.external (libSpill u) (ChildSlots s) :=
    (init.widen (by unfold SpanAt ChildSlots; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt ChildSlots; intros; omega))
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨v,ret,path,keep⟩ := pushedLength w edge safe p.wide target input room ok d
    (by unfold ChildSlots; intros; omega)
  have ch : Changed t.external v.external (ChildSlots s) := ret.mem.symm ▸ d
  have q : Callee s v j Nowhere := by
    refine ⟨p.args,ret.ready,ret.rip.trans retaddr,p.wide,p.path.join path.forget,
      p.delta.trans (ch.widen ?_),(keep 5 (by decide)).trans p.bp,?_⟩
    · intro k h; left; unfold ChildSlots at h; omega
    · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]
  have := p.args.tagNat
  have := p.args.room.1
  have := p.args.room.2
  exact ⟨v,⟨q,(keep 3 (by decide)).trans p.batch,
      (ch.load _ _ (by omega) (by unfold ChildSlots; intros; omega)).trans p.saved,
      by rw [dword,keep 15 (by decide)]; exact p.ident,
      by rw [dword,keep 14 (by decide)]; exact p.payload⟩,ret.value,keep,path⟩

theorem addPayloadLength (p : AddAt s t ancestor 0x48dc tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (src : dword t 1 = BitVec.ofNat 32 data) (path : CertWalk s t) :
    ∃ u, AddAt s u ancestor 0x48fc tag id data ∧
      gpr u 0 = BitVec.ofNat 64 ys.length ∧ gpr u 13 = decoded ∧ CertWalk s u := by
  have := h.payload.small
  obtain ⟨a,ha,ga⟩ := x48dc (CertCursor.start (p.site stageFound))
  rw [src,u32_widen (by omega)] at ga
  have val : gpr a 0 = BitVec.ofNat 64 data := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := x48de ha
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  obtain ⟨c,hc,gc⟩ := x48e2 hb
  have pc := p.later hc.toCursor (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have ea : gpr c 1 + (gpr c 0 <<< (2 : Nat)) + 0xc = cell data 12 := by rw [gc,gb]; rfl
  obtain ⟨l,hl,field,text⟩ := (h.tempString pc.toCallee h.payload).source
  obtain ⟨d,hd,gd⟩ := x48e9 (CertCursor.start (pc.site stageFound)) (pc.loaded.read (ea.symm ▸ cell_area h.payload.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x48ed hd
  obtain ⟨f,hf,gf⟩ := x48f4 he
  have addr : gpr e 7 + gpr e 13 = bump decoded l := by rw [BitVec.add_comm,ge,gd]; rfl
  rw [addr] at gf
  have pf := pc.later hf.toCursor (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
    (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  obtain ⟨g,w,edge⟩ := x48f7 (pf.site stageFound) pf.pushRoom
  obtain ⟨u,q,len,keep,walk⟩ := readLength (bs := ys) pf w edge (by decide)
    (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [hf.mem,gf]; exact text)
  exact ⟨u,q,len,by rw [keep 13 (by decide),gf,ge]; rfl,
    path.join (hc.cert.join (hf.cert.join walk))⟩

theorem addIdLength (p : AddAt s t ancestor 0x490c tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (str : StringRow s.external id xs)
    (ptr : gpr t 13 = decoded) (count : gpr t 9 = BitVec.ofNat 64 ys.length)
    (zero : gpr t 12 = 0) (path : CertWalk s t) :
    ∃ u, AddAt s u ancestor 0x492f tag id data ∧
      gpr u 0 = BitVec.ofNat 64 xs.length ∧ gpr u 9 = BitVec.ofNat 64 ys.length ∧ gpr u 12 = 0 ∧ CertWalk s u := by
  have := str.small
  obtain ⟨a,ha,ga⟩ := x490c (CertCursor.start (p.site stageFound))
  rw [p.ident,u32_widen (by omega)] at ga
  have val : gpr a 0 = BitVec.ofNat 64 id := by rw [ga]; rfl
  obtain ⟨b,hb,gb⟩ := x490f ha
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  obtain ⟨c,hc,gc⟩ := x4913 hb
  have pc := p.later hc.toCursor (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have ea : gpr c 1 + (gpr c 0 <<< (2 : Nat)) + 0xc = cell id 12 := by rw [gc,gb]; rfl
  obtain ⟨l,hl,field,text⟩ := (h.tempString pc.toCallee str).source
  obtain ⟨d,hd,gd⟩ := x491a (CertCursor.start (pc.site stageFound)) (pc.loaded.read (ea.symm ▸ cell_area str.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x491e hd
  have base : gpr d 13 = decoded := by rw [gd,gc,gb,ga]; exact ptr
  rw [base] at ge
  obtain ⟨f,hf,gf⟩ := x4921 he
  obtain ⟨g,hg,gg⟩ := x4924 hf
  have pg := pc.later hg.toCursor (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
    (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
  obtain ⟨v,w,edge⟩ := x4927 (pg.site stageFound) pg.pushRoom
  obtain ⟨r,pr,len,keep,walk⟩ := readLength (bs := xs) pg w edge (by decide)
    (Nat.lt_of_lt_of_le (by decide) p.wide)
    (by rw [hg.mem,gg,gf,ge,gd]; exact text)
  obtain ⟨u,hu,gu⟩ := x492c (CertCursor.start (pr.site stageFound))
  have pu := pr.later hu.toCursor (by rw [gu]; rfl) (by rw [gu]; rfl)
    (by rw [gu]; rfl) (by rw [gu]; rfl) (by rw [gu]; rfl)
  refine ⟨u,pu,by rw [gu]; exact len,?_,?_,
    path.join (hc.cert.join (hg.cert.join (walk.join hu.cert)))⟩
  · rw [gu,keep 13 (by decide),gg,gf,ge,gd,gc,gb,ga]; exact count
  · rw [gu]; exact (keep 12 (by decide)).trans (by rw [gg,gf,ge,gd,gc,gb,ga]; exact zero)

theorem addLengths (p : AddAt s t ancestor 0x48dc tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (src : dword t 1 = BitVec.ofNat 32 data) (path : CertWalk s t) :
    ∃ u, AddAt s u ancestor 0x492f tag id data ∧
      gpr u 0 = BitVec.ofNat 64 xs.length ∧ gpr u 9 = BitVec.ofNat 64 ys.length ∧ gpr u 12 = 0 ∧ CertWalk s u := by
  obtain ⟨a,pa,len,base,first⟩ := addPayloadLength p h src path
  obtain ⟨b,hb,gb⟩ := x48fc (CertCursor.start (pa.site stageFound))
  rw [len] at gb
  obtain ⟨c,hc,gc⟩ := x48ff hb
  rw [BitVec.xor_self] at gc
  obtain ⟨d,hd,gd⟩ := x4902 hc
  obtain ⟨e,he,ge,fe⟩ := x4907 hd
  obtain ⟨f,hf,gf⟩ := x490a he
  have idx : dword d 15 = BitVec.ofNat 32 id := by rw [dword,gd,gc,gb]; exact pa.ident
  rw [fe,idx] at hf
  have pf := pa.later hf.toCursor (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl)
    (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl) (by rw [gf,ge,gd,gc,gb]; rfl)
  have count : gpr f 9 = BitVec.ofNat 64 ys.length := by rw [gf,ge,gd,gc,gb]; rfl
  have zero : gpr f 12 = 0 := by rw [gf,ge,gd,gc]; rfl
  have name := h.name
  split at name
  · next z =>
    rw [z] at pf ⊢
    exact ⟨f,pf,by rw [gf,ge,gd,name]; rfl,count,zero,first.join hf.cert⟩
  · next nz =>
    have ne : BitVec.ofNat 32 id ≠ 0 := by
      rw [Ne,← BitVec.toNat_inj,u32_nat (by have := name.small; omega)]; exact nz
    rw [beq_eq_false_iff_ne.mpr ne] at pf
    exact addIdLength pf h name (by rw [gf,ge,gd,gc,gb]; exact base) count zero (first.join hf.cert)

omit [StackModel σ] in
theorem addAmount (p : AddAt s t ancestor 0x492f tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (key : gpr t 0 = BitVec.ofNat 64 xs.length) (payload : gpr t 9 = BitVec.ofNat 64 ys.length)
    (zero : gpr t 12 = 0) (path : CertWalk s t) :
    ∃ u, AddAt s u ancestor 0x493f tag id data ∧
      dword u 0 = BitVec.ofNat 32 xs.length ∧ dword u 9 = BitVec.ofNat 32 ys.length ∧
      dword u 1 = BitVec.ofNat 32 (added id xs ys) ∧ dword u 12 = 0 ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x492f (CertCursor.start (p.site stageFound))
  rw [key,rowStep,u32_narrow] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4932 ha
  obtain ⟨c,hc,gc⟩ := x4935 hb
  have eq : dword a 15 = BitVec.ofNat 32 id := by rw [dword,ga]; exact p.ident
  have k : dword b 1 = BitVec.ofNat 32 (xs.length + 1) := by rw [dword,gb,ga]; exact low32 _
  have i : dword b 15 = BitVec.ofNat 32 id := by rw [dword,gb]; exact eq
  rw [fb,eq,k,i] at gc
  have extra : dword c 1 = BitVec.ofNat 32 (if id = 0 then 0 else xs.length+1) := by
    by_cases z : id = 0
    · rw [dword,gc,z]; rfl
    · have ne : BitVec.ofNat 32 id ≠ 0 := by
        rw [Ne,← BitVec.toNat_inj,u32_nat (by have := h.idBound; omega)]; exact z
      rw [dword,gc,beq_eq_false_iff_ne.mpr ne,ite_eq_right z]
      exact low32 _
  have len : dword c 9 = BitVec.ofNat 32 ys.length := by
    have val : gpr c 9 = BitVec.ofNat 64 ys.length := by rw [gc,gb,ga]; exact payload
    rw [dword,val,u32_narrow]
  obtain ⟨d,hd,gd⟩ := x4939 hc
  rw [extra,len,← BitVec.ofNat_add] at gd
  have part : dword d 1 = BitVec.ofNat 32 ((if id = 0 then 0 else xs.length+1) + ys.length) := by
    rw [dword,gd]; exact low32 _
  obtain ⟨u,hu,gu⟩ := x493c hd
  rw [part] at gu
  have pu := p.later hu.toCursor (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl)
    (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl)
  refine ⟨u,pu,?_,?_,?_,?_,path.join hu.cert⟩
  · have val : gpr u 0 = BitVec.ofNat 64 xs.length := by rw [gu,gd,gc,gb,ga]; exact key
    rw [dword,val,u32_narrow]
  · rw [dword,gu,gd]; exact len
  · rw [dword,gu,added,BitVec.ofNat_add _ 5]; exact low32 _
  · rw [dword,gu,gd,gc,gb,ga]; exact congrArg (BitVec.setWidth 32) zero

theorem addCapacity (p : AddAt s t ancestor 0x493f tag id data)
    (h : AddArgs s ancestor num size tag id data xs ys)
    (key : dword t 0 = BitVec.ofNat 32 xs.length) (payload : dword t 9 = BitVec.ofNat 32 ys.length)
    (amt : dword t 1 = BitVec.ofNat 32 (added id xs ys)) (zero : dword t 12 = 0)
    (path : CertWalk s t) (safe : SafeReturn (stackTop s)) :
    (if size + added id xs ys ≤ 1048576 then
      ∃ u, StageReady s u ancestor 0x4951 size tag id data xs ys ∧ CertWalk s u
    else Rejected s) := by
  have := h.size
  have := h.parent.depth
  have := h.parent.room.2
  have := h.parent.localNat 476 (by decide)
  have addr : gpr t 3 + 4 = frameAt ancestor 476 := by rw [p.batch,sizeSlot]
  obtain ⟨a,ha,ga⟩ := x493f (CertCursor.start (p.site stageFound))
    (by rw [addr]; exact p.loaded.read (.inr (.inl (by omega))))
  rw [addr,h.sizeNow p.toCallee] at ga
  obtain ⟨b,hb,gb⟩ := x4942 ha
  obtain ⟨c,hc,gc⟩ := x4947 hb
  have cap : dword b 6 = BitVec.ofNat 32 1048576 := by rw [dword,gb]; rfl
  have used : dword b 2 = BitVec.ofNat 32 size := by rw [dword,gb,ga]; exact low32 _
  rw [cap,used,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)] at gc
  have avail : dword c 6 = BitVec.ofNat 32 (1048576-size) := by rw [dword,gc]; exact low32 _
  have cost : dword c 1 = BitVec.ofNat 32 (added id xs ys) := by rw [dword,gc,gb,ga]; exact amt
  obtain ⟨d,hd,gd,fd⟩ := x4949 hc
  have pd := p.later hd.toCursor (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have loc : gpr d 5 + (-44#64) = tagSlot s := by rw [pd.bp]; rfl
  obtain ⟨e,he,ge,fe⟩ := x494b (CertCursor.start (pd.site stageFound))
    (by rw [loc]; exact pd.loaded.read pd.args.tagArea)
  rw [loc,show memLoad _ _ 32 = _ from pd.saved] at ge
  obtain ⟨u,hu,gu⟩ := x494f he
  rw [fe,fd,cost,avail,u32_nat h.addedBound,u32_nat (by omega)] at hu
  have pu := pd.later hu.toCursor (by rw [gu,ge]; rfl) (by rw [gu,ge]; rfl)
    (by rw [gu,ge]; rfl) (by rw [gu,ge]; rfl) (by rw [gu,ge]; rfl)
  have cert := path.join (hd.cert.join hu.cert)
  split
  · next ok =>
    rw [decide_eq_true (show added id xs ys ≤ 1048576-size by omega)] at pu
    refine ⟨u,⟨pu,?_,?_,?_,?_,?_⟩,cert⟩
    · rw [dword,gu,ge,gd,gc,gb,ga]; exact key
    · rw [dword,gu,ge,gd,gc,gb,ga]; exact payload
    · rw [dword,gu,ge,gd]; exact cost
    · rw [dword,gu,ge,gd,gc]; exact used
    · rw [dword,gu,ge]; exact low32 _
  · next bad =>
    rw [decide_eq_false (show ¬ added id xs ys ≤ 1048576-size by omega)] at pu
    apply rejectAdd pu.toCallee cert safe
    rw [dword,gu,ge,gd,gc,gb,ga]; exact zero

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Insert
