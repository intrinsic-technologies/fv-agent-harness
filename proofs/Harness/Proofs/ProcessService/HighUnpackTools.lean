import Harness.Proofs.ProcessService.HighUnpackSearch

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

structure Valid (s t : X86.State σ) (pc : Nat) (bits : BitVec 32) : Prop extends Position s t pc where
  strings : gpr t 14 = decoded
  tableBase : gpr t 6 = values
  current : dword t 12 = bits

def Pass (s t : X86.State σ) (bits : BitVec 32) (ok : Bool) : Prop :=
  if ok then Valid s t 0x45b9 bits else Position s t 0x45d1

variable [Separate σ] [StackModel σ]

theorem finishTest (p : Valid s t 0x45af bits) (test : dword t 0 = if ok then 1 else 0) :
    ∃ u, Pass s u bits ok ∧ u.external = t.external := by
  obtain ⟨a,ha,ga,fa⟩ := x45af (CertCursor.start p.site)
  obtain ⟨b,hb,gb⟩ := x45b1 ha
  rw [fa,test] at hb
  cases ok
  · obtain ⟨c,hc,gc⟩ := x45b3 hb
    have pc := p.toPosition.later hc (by rw [gc,gb,ga]) (by rw [gc,gb,ga])
    exact ⟨c,pc,hc.mem⟩
  ·
    have pb := p.toPosition.later hb (by rw [gb,ga]) (by rw [gb,ga])
    have valid : Valid s b 0x45b9 bits :=
      ⟨pb,by rw [gb,ga]; exact p.strings,by rw [gb,ga]; exact p.tableBase,
        by rw [dword,gb,ga]; exact p.current⟩
    exact ⟨b,valid,hb.mem⟩

theorem testMask (p : ExtraScan s t 0x4595 i k bs) (hk : k < 25)
    (small : i ≤ 65536) (kind : n < 32) (tag : field32 s.external (cell i 0) n)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits) :
    ∃ u, Pass s u bits (accepts k n) ∧ u.external = t.external := by
  have addr : gpr t 15 + (gpr t 12 <<< (0 : Nat)) + 0x18 = pcAt (extraAt k + 24) := by
    rw [p.base,p.index,BitVec.shiftLeft_zero,BitVec.add_comm (BitVec.ofNat 64 (k*28)),
      extraAt,pcAt,pcAt,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have := constantAddr (i := extraAt k + 24) (by unfold extraAt; omega)
  unfold extraAt at this
  have rd : DataReadable t (pcAt (extraAt k + 24)) 4 :=
    p.constants.readable t rfl _ _ (by unfold extraAt; omega) (by unfold extraAt; omega)
  obtain ⟨a,ha,ga⟩ := x4595 (CertCursor.start p.site) (addr.symm ▸ rd)
  rw [addr,loadMask p.constants hk] at ga
  have pa := p.toPosition.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  have loc : gpr a 3 + 0 = cell i 0 := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,ga]; exact p.row
  obtain ⟨b,hb,gb⟩ := x459a (CertCursor.start pa.site) (pa.loaded.read (loc.symm ▸ cell_area small (by decide)))
  rw [loc,pa.table small (by decide),show memLoad _ _ 32 = _ from tag] at gb
  obtain ⟨c,hc,gc⟩ := x459c hb
  obtain ⟨d,hd,gd,fd⟩ := x459e hc
  have tagReg : dword c 2 = BitVec.ofNat 32 n := by
    rw [dword,gc,gb]; exact low32 _
  have maskReg : dword c 1 = BitVec.ofNat 32 (mask k) := by
    rw [dword,gc,gb,ga]; exact low32 _
  rw [maskReg,tagReg,bitOffset,u32_nat (by omega),Nat.mod_eq_of_lt kind] at fd
  obtain ⟨e,he,ge⟩ := x45a1 hd
  have zero : gpr d 0 = 0 := by rw [gd,gc,BitVec.xor_self]; rfl
  rw [fd,zero] at ge
  have pe := pa.later he (by rw [ge,gd,gc,gb]; rfl) (by rw [ge,gd,gc,gb]; rfl)
  obtain ⟨f,hf,gf⟩ := x45a4 (CertCursor.start pe.site) (pe.localRead 48 (by decide))
  rw [pe.frame 48,he.mem,ha.mem] at gf
  obtain ⟨g,hg,gg⟩ := x45a8 hf
  have pg := pe.later hg (by rw [gg,gf]; rfl) (by rw [gg,gf]; rfl)
  have val : Valid s g 0x45af bits := ⟨pg,
    by rw [gg,gf,ge,gd,gc,gb,ga]; exact p.strings,by rw [gg]; rfl,
    by rw [dword,gg,gf]; exact saved⟩
  obtain ⟨u,pu,mem⟩ := finishTest (ok := accepts k n) val (by
    rw [dword,gg,gf,ge,accepts]
    cases (BitVec.ofNat 32 (mask k)).getLsbD n <;> rfl)
  exact ⟨u,pu,mem.trans (hg.mem.trans (he.mem.trans ha.mem))⟩

structure Traversal (s t : X86.State σ) (pc stop i : Nat) (bits : BitVec 32) : Prop
    extends Valid s t pc bits where
  pos : dword t 15 = BitVec.ofNat 32 i
  limit : dword t 0 = BitVec.ofNat 32 stop

omit [StackModel σ] in
theorem readChild (p : Traversal s t 0x4572 stop i bits) (h : Header s.external i j n) :
    ∃ u, Traversal s u (kindPC n) stop i bits ∧ u.external = t.external ∧
      dword u 1 = BitVec.ofNat 32 n ∧ gpr u 2 = rowIndex i := by
  have := h.step
  have := h.bound
  have := h.small
  obtain ⟨a,ha,ga⟩ := x4572 (CertCursor.start p.site)
  rw [p.pos,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4575 ha
  have idx : gpr a 1 = BitVec.ofNat 64 i := by rw [ga]; rfl
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.toPosition.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have addr : gpr b 6 + (gpr b 2 <<< (2 : Nat)) + 0 = cell i 0 := by
    have base : gpr b 6 = values := by rw [gb,ga]; exact p.tableBase
    rw [base,gb]; rfl
  obtain ⟨c,hc,gc⟩ := x4579 (CertCursor.start pb.site)
    (pb.loaded.read (addr.symm ▸ cell_area (by omega) (by decide)))
  rw [addr,pb.table (by omega) (by decide),show memLoad _ _ 32 = _ from h.tag] at gc
  obtain ⟨d,hd,gd,fd⟩ := x457c hc
  obtain ⟨e,he,ge⟩ := x457f hd
  have kind : dword c 1 = BitVec.ofNat 32 n := by rw [dword,gc]; exact low32 _
  rw [fd,kind,show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,beq32 (by omega) (by decide)] at he
  have branch : (if !(n == 1) then 0x458b else 0x4581 : Nat) = kindPC n := by
    unfold kindPC; cases n == 1 <;> rfl
  rw [branch] at he
  have pe := pb.later he (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
  refine ⟨e,⟨⟨pe,?_,?_,?_⟩,?_,?_⟩,he.mem.trans hb.mem,?_,?_⟩
  · rw [ge,gd,gc,gb,ga]; exact p.strings
  · rw [ge,gd,gc,gb,ga]; exact p.tableBase
  · rw [dword,ge,gd,gc,gb,ga]; exact p.current
  · rw [dword,ge,gd,gc,gb,ga]; exact p.pos
  · rw [dword,ge,gd,gc,gb,ga]; exact p.limit
  · rw [dword,ge,gd]; exact kind
  · rw [ge,gd,gc,gb]; rfl

omit [StackModel σ] in
theorem nextChild (p : Traversal s t 0x4581 stop i bits) (h : Header s.external i j n)
    (hi : stop ≤ 65537) (idx : gpr t 2 = rowIndex i) :
    ∃ u, Traversal s u (siblingPC j stop) stop j bits ∧ u.external = t.external ∧
      dword u 1 = dword t 1 := by
  have := h.step
  have := h.bound
  have addr : gpr t 6 + (gpr t 2 <<< (2 : Nat)) + 4 = cell i 4 := by
    rw [p.tableBase,idx]; rfl
  obtain ⟨a,ha,ga⟩ := x4581 (CertCursor.start p.site)
    (p.loaded.read (addr.symm ▸ cell_area (by omega) (by decide)))
  rw [addr,p.toPosition.table (by omega) (by decide),show memLoad _ _ 32 = _ from h.next] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4586 ha
  obtain ⟨c,hc,gc⟩ := x4589 hb
  have pos : dword a 15 = BitVec.ofNat 32 j := by rw [dword,ga]; exact low32 _
  have limit : dword a 0 = BitVec.ofNat 32 stop := by rw [dword,ga]; exact p.limit
  rw [fb,pos,limit,u32_nat (by omega),u32_nat (by omega)] at hc
  have pc := p.toPosition.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  refine ⟨c,⟨⟨pc,?_,?_,?_⟩,?_,?_⟩,hc.mem,?_⟩
  · rw [gc,gb,ga]; exact p.strings
  · rw [gc,gb,ga]; exact p.tableBase
  · rw [dword,gc,gb,ga]; exact p.current
  · rw [dword,gc,gb]; exact pos
  · rw [dword,gc,gb]; exact limit
  · rw [dword,gc,gb,ga]; rfl

theorem lastChild (p : Valid s t 0x458b bits) (kind : dword t 1 = BitVec.ofNat 32 n)
    (small : n < 32) :
    ∃ u, Pass s u bits (n == 1) ∧ u.external = t.external := by
  obtain ⟨a,ha,ga⟩ := x458b (CertCursor.start p.site)
  rw [BitVec.xor_self] at ga
  obtain ⟨b,hb,gb,fb⟩ := x458d ha
  obtain ⟨c,hc,gc⟩ := x4590 hb
  have tag : dword a 1 = BitVec.ofNat 32 n := by rw [dword,ga]; exact kind
  have zero : gpr b 0 = 0 := by rw [gb,ga]; rfl
  rw [fb,tag,zero,show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,beq32 (by omega) (by decide)] at gc
  obtain ⟨d,hd,gd⟩ := x4593 hc
  have pd := p.toPosition.later hd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have valid : Valid s d 0x45af bits := ⟨pd,by rw [gd,gc,gb,ga]; exact p.strings,
    by rw [gd,gc,gb,ga]; exact p.tableBase,by rw [dword,gd,gc,gb,ga]; exact p.current⟩
  obtain ⟨u,pu,mem⟩ := finishTest (ok := n == 1) valid (by
    rw [dword,gd,gc]; cases n == 1 <;> rfl)
  exact ⟨u,pu,mem.trans hd.mem⟩

theorem childLoop (p : Traversal s t 0x4572 stop i bits)
    (h : Children s.external stop i ks) (lt : i < stop) (upper : stop ≤ 65537) :
    ∃ u, Pass s u bits (ks.all (· == 1)) ∧ u.external = t.external := by
  induction h generalizing t with
  | nil => omega
  | @cons i j n ks hd tail ih =>
    obtain ⟨a,pa,ma,kind,idx⟩ := readChild p hd
    unfold kindPC at pa
    rw [List.all_cons]
    by_cases obj : (n == 1) = true
    · rw [ite_eq_left obj] at pa
      obtain ⟨b,pb,mb,keep⟩ := nextChild pa hd upper idx
      rw [obj,Bool.true_and]
      unfold siblingPC at pb
      by_cases more : j < stop
      · rw [decide_eq_true more] at pb
        obtain ⟨u,pu,mu⟩ := ih pb more
        exact ⟨u,pu,mu.trans (mb.trans ma)⟩
      rw [decide_eq_false more] at pb
      have empty := tail.range.2.mp (Nat.le_antisymm tail.range.1 (by omega))
      obtain ⟨u,pu,mu⟩ := lastChild pb.toValid (keep.trans kind) hd.small
      rw [obj] at pu
      rw [empty,List.all_nil]
      exact ⟨u,pu,mu.trans (mb.trans ma)⟩
    rw [ite_eq_right obj] at pa
    obtain ⟨u,pu,mu⟩ := lastChild pa.toValid kind hd.small
    have fail : (n == 1) = false := Bool.eq_false_iff.mpr obj
    rw [fail] at pu ⊢
    exact ⟨u,pu,mu.trans ma⟩

theorem childStart (p : Position s t 0x4557)
    (h : Header s.external i stop n) (children : Children s.external stop (i+1) ks)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits)
    (offset : memLoad t.external (frameAt s 64) 64 = rowIndex i)
    (strings : gpr t 14 = decoded) (pos : dword t 15 = BitVec.ofNat 32 i) :
    ∃ u, Pass s u bits (ks.all (· == 1)) ∧ u.external = t.external := by
  have := h.bound
  have := h.step
  obtain ⟨a,ha,ga⟩ := x4557 (CertCursor.start p.site)
  rw [pos,show BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i+1) from
    (BitVec.ofNat_add i 1).symm] at ga
  obtain ⟨b,hb,gb,_⟩ := x455a ha
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,hc,gc⟩ := x4561 (CertCursor.start pb.site) (pb.localRead 64 (by decide))
  rw [pb.frame 64,hb.mem,offset] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by rw [gc]; rfl)
  have loc : gpr c 6 + (gpr c 0 <<< (2 : Nat)) + 4 = cell i 4 := by rw [gc,gb]; rfl
  obtain ⟨d,hd,gd⟩ := x4565 (CertCursor.start pc.site)
    (pc.loaded.read (loc.symm ▸ cell_area (by omega) (by decide)))
  rw [loc,pc.table (by omega) (by decide),show memLoad _ _ 32 = _ from h.next] at gd
  obtain ⟨e,he,ge,fe⟩ := x4569 hd
  obtain ⟨f,hf,gf⟩ := x456c he
  have idx : dword d 15 = BitVec.ofNat 32 (i+1) := by rw [dword,gd,gc,gb,ga]; exact low32 _
  have limit : dword d 0 = BitVec.ofNat 32 stop := by rw [dword,gd]; exact low32 _
  rw [fe,idx,limit,u32_nat (by omega),u32_nat (by omega)] at hf
  have pf := pc.later hf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  have mf := hf.mem.trans (hc.mem.trans hb.mem)
  by_cases full : i+1 < stop
  · rw [decide_eq_true full] at pf
    obtain ⟨g,hg,gg⟩ := x456e (CertCursor.start pf.site) (pf.localRead 48 (by decide))
    rw [pf.frame 48,mf] at gg
    have pg := pf.later hg (by rw [gg]; rfl) (by rw [gg]; rfl)
    have scan : Traversal s g 0x4572 stop (i+1) bits :=
      ⟨⟨pg,by rw [gg,gf,ge,gd,gc,gb,ga]; exact strings,by rw [gg,gf,ge,gd,gc,gb]; rfl,
        by rw [dword,gg]; exact saved⟩,by rw [dword,gg,gf,ge]; exact idx,
        by rw [dword,gg,gf,ge]; exact limit⟩
    obtain ⟨u,pu,mu⟩ := childLoop scan children full h.bound
    exact ⟨u,pu,mu.trans (hg.mem.trans mf)⟩
  rw [decide_eq_false full] at pf
  obtain ⟨g,hg,gg⟩ := x45b5 (CertCursor.start pf.site) (pf.localRead 48 (by decide))
  rw [pf.frame 48,mf] at gg
  have pg := pf.later hg (by rw [gg]; rfl) (by rw [gg]; rfl)
  have empty := children.range.2.mp (by omega)
  rw [empty,List.all_nil]
  have val : Valid s g 0x45b9 bits := ⟨pg,by rw [gg,gf,ge,gd,gc,gb,ga]; exact strings,
    by rw [gg,gf,ge,gd,gc,gb]; rfl,by rw [dword,gg]; exact saved⟩
  exact ⟨g,val,hg.mem.trans mf⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified
