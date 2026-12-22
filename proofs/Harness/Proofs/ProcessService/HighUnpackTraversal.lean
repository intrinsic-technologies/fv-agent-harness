import Harness.Proofs.ProcessService.HighUnpackMember

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
open Transport (CertCursor CertWalk CertStep SafeReturn HighStrcmp certMemsetRet)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u v : X86.State σ} {i j k stop pc n : Nat} {x : Word}
    {bs xs ys : Bytes} {bits : BitVec 32} {ok : Bool} {ks : List Nat}
    {obj : Nat} {f : Index} {vs : List Member}

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem nextMember (p : Advanced s t obj i f) (h : Header s.external i j n)
    (root : Header s.external obj stop 1) :
    ∃ u, Outer s u (memberPC j stop) obj j f := by
  have := h.step
  have := h.bound
  have := root.step
  have := root.bound
  obtain ⟨a,ha,ga⟩ := x45b9 (CertCursor.start p.site) (p.localRead 64 (by decide))
  rw [p.frame 64,p.row] at ga
  have pa := p.toPosition.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  have addr : gpr a 6 + (gpr a 0 <<< (2 : Nat)) + 4 = cell i 4 := by
    have base : gpr a 6 = values := by rw [ga]; exact p.tableBase
    rw [base,ga]; rfl
  obtain ⟨b,hb,gb⟩ := x45bd (CertCursor.start pa.site)
    (pa.loaded.read (addr.symm ▸ cell_area (by omega) (by decide)))
  rw [addr,pa.table (by omega) (by decide),show memLoad _ _ 32 = _ from h.next] at gb
  have pb := pa.later hb (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,hc,gc⟩ := x45c2 (CertCursor.start pb.site) (pb.localRead 80 (by decide))
  rw [pb.frame 80,hb.mem,ha.mem,p.locals.last] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by rw [gc]; rfl)
  have loc : gpr c 0 + 0 = cell obj 4 := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gc]; rfl
  obtain ⟨d,hd,gd,fd⟩ := x45c6 (CertCursor.start pc.site)
    (pc.loaded.read (loc.symm ▸ cell_area (by omega) (by decide)))
  have pos : dword c 15 = BitVec.ofNat 32 j := by rw [dword,gc,gb]; exact low32 _
  rw [loc,pc.table (by omega) (by decide),show memLoad _ _ 32 = _ from root.next,pos,
    u32_nat (by omega),u32_nat (by omega)] at fd
  obtain ⟨e,he,ge⟩ := x45c9 hd
  rw [fd] at he
  have pe := pc.later he (by rw [ge,gd]) (by rw [ge,gd])
  refine ⟨e,⟨⟨pe,?_,?_,?_⟩,?_,?_⟩⟩
  · rw [ge,gd,gc,gb,ga]; exact p.strings
  · rw [ge,gd,gc,gb,ga]; exact p.tableBase
  · rw [dword,ge,gd,gc,gb,ga]; exact p.current
  · rw [he.mem,hc.mem,hb.mem,ha.mem]; exact p.locals
  · rw [dword,ge,gd]; exact pos

theorem invalid (p : Position s t 0x45d1) : ∃ u, Result s u none ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x45d1 (CertCursor.start p.site)
  rw [BitVec.xor_self] at ga
  have pa := p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨u,pu,_,walk⟩ := finish (val := 0) pa (by rw [dword,ga]; rfl)
  exact ⟨u,pu,walk⟩

theorem complete (p : Outer s t 0x45cf obj i f) : ∃ u, Result s u (some f) ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x45cf (CertCursor.start p.site)
  have pa := p.toPosition.later ha (by rw [ga]) (by rw [ga])
  obtain ⟨u,pu,mem,walk⟩ := finish (val := f.bits) pa (by rw [dword,ga]; exact p.current)
  refine ⟨u,⟨pu,?_⟩,walk⟩
  rw [mem,ha.mem]; exact p.locals.slots

theorem outerLoop (cmp : HighStrcmp) (p : Outer s t 0x4473 obj i f)
    (root : Header s.external obj stop 1) (arg : dword s 7 = BitVec.ofNat 32 obj)
    (h : Members s.external stop i vs) (lt : i < stop) :
    ∃ u, Result s u (reduce obj f vs) ∧ CertWalk s u := by
  have := root.step
  have := root.bound
  induction h generalizing f t with
  | nil => omega
  | @cons i j v vs hd tail ih =>
    obtain ⟨a,pa,cur⟩ := spillMember p hd.row.small
    obtain ⟨b,pb⟩ := scanMember cmp pa hd cur (by omega) arg
    rw [reduce]
    cases eq : advance obj f v with
    | none =>
      rw [eq] at pb
      exact invalid pb
    | some g =>
      rw [eq] at pb
      obtain ⟨c,pc⟩ := nextMember (f := g) (obj := obj) pb hd.header root
      unfold memberPC at pc
      by_cases more : j < stop
      · rw [decide_eq_true more] at pc
        exact ih pc more
      rw [decide_eq_false more] at pc
      have emptyTail := tail.range.2.mp (Nat.le_antisymm tail.range.1 (by omega))
      rw [emptyTail]
      exact complete pc

structure Start (s t : X86.State σ) (obj : Nat) : Prop extends Position s t 0x442a where
  object : memLoad t.external (frameAt s 56) 64 = gpr s 7
  arg : gpr t 6 = gpr s 6
  offset : gpr t 3 = rowIndex obj

structure Initialized (s t : X86.State σ) (pc obj : Nat) : Prop extends Position s t pc where
  object : memLoad t.external (frameAt s 56) 64 = gpr s 7
  arg : gpr t 13 = gpr s 6
  offset : gpr t 3 = rowIndex obj
  zero : dword t 12 = 0
  slots : Grid t.external (gpr s 6) empty

theorem start (h : Binary.Site unpackCode s 0x43fb) (args : Args s)
    (small : obj ≤ 65536) (arg : dword s 7 = BitVec.ofNat 32 obj)
    (tag : field32 s.external (cell obj 0) n) (bound : n < 32)
    (safe : SafeReturn (stackTop s)) :
    if n = 1 then ∃ t, Start s t obj else ∃ t, Result s t none ∧ CertWalk s t := by
  obtain ⟨a,pa,bp⟩ := unpackSave (savedLayout args.room args.loaded args.target unpackFound) h
  obtain ⟨b,hb,gb⟩ := x4408 (CertCursor.start pa.toSite)
  have pb : Position s b 0x440c := by
    have path := pa.cert.join hb.cert
    refine ⟨⟨args,hb.ready,hb.rip,h.wide,path.forget,?_,?_,?_⟩,safe,path⟩
    · rw [hb.mem,pa.mem]; exact Changed.refl
    · rw [gb]; exact bp
    · change gpr b 4 = _
      rw [gb]
      change stackPtr a - 40 = _
      rw [pa.sp]
  obtain ⟨c,wc⟩ := x440c pb.site (pb.localWrite 56 (by decide))
  have idx : gpr b 7 = gpr s 7 := by rw [gb]; exact pa.keep 7 (by decide) (by decide)
  rw [pb.frame 56,idx] at wc
  obtain ⟨pc,_,mem⟩ := pb.store wc (by decide) (by decide)
  obtain ⟨d,hd,gd⟩ := x4410 (CertCursor.start pc.site)
  have input : dword c 7 = BitVec.ofNat 32 obj := by rw [dword,wc.regs,idx]; exact arg
  rw [input,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x4412 hd
  have pos : gpr d 0 = BitVec.ofNat 64 obj := by rw [gd]; rfl
  rw [pos,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  obtain ⟨r,hr,gr⟩ := x4416 he
  obtain ⟨g,hg,gg⟩ := x441d hr
  rw [BitVec.xor_self] at gg
  have pg := pc.later hg (by rw [gg,gr,ge,gd]; rfl) (by rw [gg,gr,ge,gd]; rfl)
  have addr : gpr g 0 + (gpr g 3 <<< (2 : Nat)) + 0 = cell obj 0 := by
    rw [gg,gr,ge]; rfl
  obtain ⟨y,hy,gy,fy⟩ := x4420 (CertCursor.start pg.site) (pg.loaded.read (addr.symm ▸ cell_area small (by decide)))
  rw [addr,pg.table small (by decide),show memLoad _ _ 32 = _ from tag,
    show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,beq32 (by omega) (by decide)] at fy
  obtain ⟨t,ht,gt⟩ := x4424 hy
  rw [fy] at ht
  have pt := pg.later ht (by rw [gt,gy]) (by rw [gt,gy])
  split
  · next isObj =>
    rw [beq_iff_eq.mpr isObj] at pt
    refine ⟨t,pt,?_,?_,?_⟩
    · rw [ht.mem,hg.mem,mem]
    · rw [gt,gy,gg,gr,ge,gd,wc.regs,gb]; exact pa.keep 6 (by decide) (by decide)
    · rw [gt,gy,gg,gr,ge]; rfl
  · next notObj =>
    rw [beq_eq_false_iff_ne.mpr notObj] at pt
    obtain ⟨u,pu,_,walk⟩ := finish (val := 0) pt (by rw [dword,gt,gy,gg]; rfl)
    exact ⟨u,pu,walk⟩

theorem initFields (p : Start s t obj) : ∃ u, Initialized s u 0x443f obj := by
  obtain ⟨a,ha,ga⟩ := x442a (CertCursor.start p.site)
  rw [p.arg] at ga
  obtain ⟨b,hb,gb⟩ := x442d ha
  rw [BitVec.xor_self] at gb
  obtain ⟨c,hc,gc⟩ := x4430 hb
  obtain ⟨d,hd,gd⟩ := x4435 hc
  obtain ⟨e,he,ge⟩ := x4438 hd
  rw [BitVec.xor_self] at ge
  have pe := p.toPosition.later he (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  obtain ⟨u,pu,bytes,du,keep⟩ := pe.memset
    (by rw [ge,gd,gc,gb,ga]; exact p.arg) (by rw [ge]; rfl) (by rw [ge,gd,gc]; rfl)
  rw [he.mem] at du
  refine ⟨u,pu,?_,?_,?_,?_,Grid.zero bytes⟩
  · have := p.args.localNat 56 (by decide)
    have := p.args.depth
    have := p.args.above
    have := p.args.top
    exact (du.load _ _ (by omega) (by unfold SpanAt nested; intros; omega)).trans p.object
  · rw [keep 13 (by decide),ge,gd,gc,gb,ga]; rfl
  · rw [keep 3 (by decide),ge,gd,gc,gb,ga]; exact p.offset
  · rw [dword,keep 12 (by decide),ge,gd,gc,gb]; rfl

theorem checkFirst (p : Initialized s t 0x443f obj)
    (root : Header s.external obj stop 1) (arg : dword s 7 = BitVec.ofNat 32 obj) :
    if obj+1 < stop then ∃ u, Initialized s u 0x4459 obj ∧ gpr u 6 = values ∧
      dword u 15 = BitVec.ofNat 32 (obj+1)
    else ∃ u, Result s u (some empty) ∧ CertWalk s u := by
  have := root.step
  have := root.bound
  obtain ⟨a,ha,ga⟩ := x443f (CertCursor.start p.site)
  have pa := p.toPosition.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,hb,gb⟩ := x4446 (CertCursor.start pa.site) (pa.localRead 56 (by decide))
  rw [pa.frame 56,ha.mem,p.object] at gb
  obtain ⟨c,hc,gc⟩ := x444a hb
  have plus : (gpr b 0 + 1).setWidth 32 = BitVec.ofNat 32 (obj+1) := by
    have first : (gpr b 0).setWidth 32 = BitVec.ofNat 32 obj := by rw [gb]; exact arg
    rw [successor32,first,BitVec.ofNat_add]; rfl
  rw [plus] at gc
  have pc := pa.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have addr : gpr c 6 + (gpr c 3 <<< (2 : Nat)) + 4 = cell obj 4 := by
    have offset : gpr c 3 = rowIndex obj := by rw [gc,gb,ga]; exact p.offset
    rw [offset,gc,gb,ga]; rfl
  obtain ⟨d,hd,gd,fd⟩ := x444e (CertCursor.start pc.site) (pc.loaded.read (addr.symm ▸ cell_area (by omega) (by decide)))
  have idx : dword c 15 = BitVec.ofNat 32 (obj+1) := by rw [dword,gc]; exact low32 _
  rw [addr,pc.table (by omega) (by decide),show memLoad _ _ 32 = _ from root.next,idx,
    u32_nat (by omega),u32_nat (by omega)] at fd
  obtain ⟨e,he,ge⟩ := x4453 hd
  rw [fd] at he
  have pe := pc.later he (by rw [ge,gd]) (by rw [ge,gd])
  have mem := he.mem.trans (hc.mem.trans ha.mem)
  have zero : dword e 12 = 0 := by rw [dword,ge,gd,gc,gb,ga]; exact p.zero
  split
  · next more =>
    rw [decide_eq_true more] at pe
    refine ⟨e,⟨pe,mem.symm ▸ p.object,?_,?_,zero,mem.symm ▸ p.slots⟩,?_,?_⟩
    · rw [ge,gd,gc,gb,ga]; exact p.arg
    · rw [ge,gd,gc,gb,ga]; exact p.offset
    · rw [ge,gd,gc,gb,ga]; rfl
    · rw [dword,ge,gd]; exact idx
  · next done =>
    rw [decide_eq_false done] at pe
    obtain ⟨u,pu,mu,walk⟩ := finish pe zero
    refine ⟨u,⟨pu,?_⟩,walk⟩
    rw [mu,mem]; exact p.slots

omit [StackModel σ] in
theorem firstMember (p : Initialized s t 0x4459 obj) (base : gpr t 6 = values)
    (pos : dword t 15 = BitVec.ofNat 32 (obj+1)) :
    ∃ u, Outer s u 0x4473 obj (obj+1) empty := by
  obtain ⟨a,ha,ga⟩ := x4459 (CertCursor.start p.site)
  rw [base,p.offset,show (0 : Word) = 0#64 from rfl,BitVec.add_zero] at ga
  obtain ⟨b,hb,gb⟩ := x445d ha
  have last : gpr a 0 + 4 = cell obj 4 := by rw [ga]; rfl
  rw [last] at gb
  have pb := p.toPosition.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,wc⟩ := x4461 pb.site (pb.localWrite 80 (by decide))
  rw [pb.frame 80] at wc
  obtain ⟨pc,dc,endPtr⟩ := pb.store wc (by decide) (by decide)
  rw [hb.mem] at dc
  obtain ⟨d,hd,gd⟩ := x4465 (CertCursor.start pc.site)
  rw [BitVec.xor_self] at gd
  obtain ⟨e,he,ge⟩ := x4468 hd
  have pe := pc.later he (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
  obtain ⟨u,wu⟩ := x446f pe.site (pe.localWrite 72 (by decide))
  rw [pe.frame 72] at wu
  obtain ⟨pu,du,output⟩ := pe.store wu (by decide) (by decide)
  rw [he.mem] at du
  have state : Saved s u.external obj empty := by
    refine ⟨?_,?_,?_,p.args.spillGrid du (by decide) (p.args.spillGrid dc (by decide) p.slots)⟩
    · rw [p.args.spillKeep du (by decide) (by decide) (by decide),
        p.args.spillKeep dc (by decide) (by decide) (by decide),p.object]
    · rw [output,ge,gd,wc.regs,gb,ga]; exact p.arg
    · rw [p.args.spillKeep du (by decide) (by decide) (by decide),endPtr,gb]; rfl
  refine ⟨u,⟨pu,?_,?_,?_⟩,state,?_⟩
  · rw [wu.regs,ge]; rfl
  · rw [wu.regs,ge,gd,wc.regs,gb,ga]; exact base
  · rw [dword,wu.regs,ge,gd]; rfl
  · rw [dword,wu.regs,ge,gd,wc.regs,gb,ga]; exact pos

theorem unpack_run (cmp : HighStrcmp)
    (h : Binary.Site unpackCode s 0x43fb) (args : Args s)
    (arg : dword s 7 = BitVec.ofNat 32 obj)
    (data : ObjectInput s.external obj n vs) (safe : SafeReturn (stackTop s)) :
    ∃ t, Result s t (unpack obj n vs) ∧ CertWalk s t := by
  have entry := start h args data.small arg data.tag data.bound safe
  unfold unpack
  split
  · next objTag =>
    rw [ite_eq_left objTag] at entry
    obtain ⟨a,pa⟩ := entry
    obtain ⟨stop,root,tail⟩ := data.object objTag
    obtain ⟨b,pb⟩ := initFields pa
    have guard := checkFirst pb root arg
    split at guard
    · next more =>
      obtain ⟨c,pc,base,pos⟩ := guard
      obtain ⟨d,pd⟩ := firstMember pc base pos
      exact outerLoop cmp pd root arg tail more
    · next done =>
      have eq := tail.range.2.mp (Nat.le_antisymm tail.range.1 (by omega))
      rw [eq,reduce]
      exact guard
  · next ne =>
    rw [ite_eq_right ne] at entry
    exact entry

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode

theorem highUnpackOfStrcmp (cmp : Transport.HighStrcmp) : HighUnpack := by
  intro σ mem bind translation events model data separate stack s obj n vs
  exact Fields.Certified.unpack_run cmp

end JobChannel.HTTPS.Agent.ServiceElf.Decode
