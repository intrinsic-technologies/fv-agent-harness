import Harness.Proofs.ProcessService.HighUnpackMetadata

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

variable {v : Member}
variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem assign (p : Position s t 0x4543) (hk : k < 20)
    (w : Checked.PutBlock t u 0x4548 (slot (gpr s 6) k) (BitVec.ofNat 32 i))
    (h : Current s t.external obj i f) :
    Position s u 0x4548 ∧ Saved s u.external obj (put f k i) ∧
      memLoad u.external (frameAt s 64) 64 = rowIndex i ∧
      (memLoad u.external (frameAt s 48) 64).setWidth 32 = f.bits := by
  obtain ⟨pu,st⟩ := Fields.assign p.toFrame hk w.toPutBlock h
  exact ⟨⟨pu,p.safe,p.cert.join (.one w.cert)⟩,st⟩

structure Advanced (s t : X86.State σ) (obj i : Nat) (f : Index) : Prop
    extends Valid s t 0x45b9 f.bits where
  locals : Saved s t.external obj f
  row : memLoad t.external (frameAt s 64) 64 = rowIndex i

theorem recordKey (p : KeyScan s t 0x453f i k) (hk : k < 20)
    (h : Current s t.external obj i f) (base : gpr t 6 = values) :
    ∃ u, Advanced s u obj i (put f k i) := by
  obtain ⟨a,ha,ga⟩ := x453f (CertCursor.start p.site) (p.localRead 72 (by decide))
  rw [p.frame 72,h.output] at ga
  have pa := p.toPosition.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  have loc : gpr a 13 + (gpr a 3 <<< (2 : Nat)) + 0 = slot (gpr s 6) k := by
    have idx : gpr a 3 = BitVec.ofNat 64 k := by rw [ga]; exact p.index
    rw [idx,ga]; rfl
  obtain ⟨b,w⟩ := x4543 pa.site (pa.loaded.write (loc.symm ▸ p.args.slotArea hk))
  have val : dword a 15 = BitVec.ofNat 32 i := by rw [dword,ga]; exact p.row
  rw [loc,val] at w
  obtain ⟨pb,state,offset,old⟩ := assign pa hk w (obj := obj) (f := f) (by rw [ha.mem]; exact h)
  obtain ⟨c,hc,gc⟩ := x4548 (CertCursor.start pb.site) (pb.localRead 48 (by decide))
  rw [pb.frame 48] at gc
  obtain ⟨d,hd,gd⟩ := x454c hc
  have maskEq : dword c 12 = f.bits := by rw [dword,gc]; exact old
  have idx : dword c 3 = BitVec.ofNat 32 k := by
    have pos : gpr c 3 = BitVec.ofNat 64 k := by rw [gc,w.regs,ga]; exact p.index
    rw [dword,pos,u32_narrow]
  rw [maskEq,idx,bitOffset,u32_nat (by omega),Nat.mod_eq_of_lt (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x4550 hd
  have pe := pb.later he (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
  refine ⟨e,⟨⟨pe,?_,?_,?_⟩,he.mem.symm ▸ state,he.mem.symm ▸ offset⟩⟩
  · rw [ge,gd,gc,w.regs,ga]; exact p.strings
  · rw [ge,gd,gc,w.regs,ga]; exact base
  · rw [dword,ge,gd]; exact low32 _

def Progress (s t : X86.State σ) (obj i : Nat) : Option Index → Prop
  | none => Position s t 0x45d1
  | some f => Advanced s t obj i f

theorem scanMember (cmp : HighStrcmp) (p : KeyScan s t 0x4493 i 0) (h : Matches s.external i j v)
    (state : Current s t.external obj i f) (small : obj ≤ 65536)
    (arg : dword s 7 = BitVec.ofNat 32 obj) :
    ∃ u, Progress s u obj i (advance obj f v) := by
  let k := search key v.name 20 0
  have bound : k ≤ 20 := (searchBound key v.name 20 0).2
  obtain ⟨a,pa,da⟩ := keyLoop cmp (fuel := 20) p h.row (by decide) rfl
  have cur := state.move p.args da
  have saved : field32 a.external (frameAt s 56) obj := by
    rw [field32,truncLoad,cur.object]; exact arg
  obtain ⟨b,pb,base,mb⟩ := dispatch pa saved small bound
  have q : KeyScan s b (route obj k) i k := pb
  have st : Current s b.external obj i f := mb.symm ▸ cur
  have useExtra (r : KeyScan s b 0x44c4 i k) :
      ∃ u, Progress s u obj i (if v.accepted then some f else none) := by
    obtain ⟨u,pu,du⟩ := checkMetadata cmp r h st.bits st.offset base
    have endState := st.move p.args du
    unfold Pass at pu
    split
    · next ok =>
      rw [ite_eq_left ok] at pu
      have done : Advanced s u obj i f := ⟨pu,endState.toSaved,endState.offset⟩
      exact ⟨u,done⟩
    · next err => rw [ite_eq_right err] at pu; exact ⟨u,pu⟩
  change ∃ u, Progress s u obj i (select obj k f v)
  unfold route at q
  unfold select
  by_cases miss : k = 20
  · rw [ite_eq_left miss] at q ⊢
    by_cases root : obj = 1
    · rw [ite_eq_left root] at q ⊢; exact useExtra q
    rw [ite_eq_right root] at q ⊢; exact ⟨b,q.toPosition⟩
  rw [ite_eq_right miss] at q ⊢
  by_cases text : obj = 1 ∧ k = 17
  · rw [ite_eq_left text] at q ⊢; exact useExtra q
  rw [ite_eq_right text] at q ⊢
  obtain ⟨u,pu⟩ := recordKey q (by omega) st base
  rw [← h.index]
  exact ⟨u,pu⟩

structure Outer (s t : X86.State σ) (pc obj i : Nat) (f : Index) : Prop
    extends Valid s t pc f.bits where
  locals : Saved s t.external obj f
  pos : dword t 15 = BitVec.ofNat 32 i

omit [StackModel σ] in
theorem spillMember (p : Outer s t 0x4473 obj i f) (small : i ≤ 65536) :
    ∃ u, KeyScan s u 0x4493 i 0 ∧ Current s u.external obj i f := by
  obtain ⟨a,wa⟩ := x4473 p.site (p.localWrite 48 (by decide))
  rw [p.frame 48] at wa
  obtain ⟨pa,da,old⟩ := p.toPosition.store wa (by decide) (by decide)
  obtain ⟨b,hb,gb⟩ := x4477 (CertCursor.start pa.site)
  have pos : dword a 15 = BitVec.ofNat 32 i := by rw [dword,wa.regs]; exact p.pos
  rw [pos,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := x447a hb
  have idx : gpr b 0 = BitVec.ofNat 64 i := by rw [gb]; rfl
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  have pc := pa.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  obtain ⟨d,wd⟩ := x447e pc.site (pc.localWrite 64 (by decide))
  rw [pc.frame 64] at wd
  obtain ⟨pd,dd,offset⟩ := pc.store wd (by decide) (by decide)
  rw [hc.mem] at dd
  have state : Current s d.external obj i f := by
    refine ⟨(p.locals.spill p.args da (by decide)).spill p.args dd (by decide),?_,?_⟩
    · rw [p.args.spillKeep dd (by decide) (by decide) (by decide),old]; exact p.current
    · rw [offset,gc]; rfl
  obtain ⟨e,he,ge⟩ := x4482 (CertCursor.start pd.site)
  have addr : gpr d 6 + (gpr d 0 <<< (2 : Nat)) + 0 = cell i 0 := by
    have base : gpr d 6 = values := by rw [wd.regs,gc,gb,wa.regs]; exact p.tableBase
    rw [base,wd.regs,gc]; rfl
  rw [addr] at ge
  obtain ⟨r,hr,gr⟩ := x4486 he
  have loc : gpr e 12 + 8 = cell i 8 := by
    have z : gpr e 12 = cell i 0 := by rw [ge]; rfl
    rw [z,cell,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]; rfl
  rw [loc] at gr
  obtain ⟨g,hg,gg⟩ := x448a hr
  obtain ⟨u,hu,gu⟩ := x4491 hg
  rw [BitVec.xor_self] at gu
  have pu := pd.later hu (by rw [gu,gg,gr,ge]; rfl) (by rw [gu,gg,gr,ge]; rfl)
  refine ⟨u,⟨pu,?_,?_,?_,?_,?_⟩,hu.mem.symm ▸ state⟩
  · rw [dword,gu,gg,gr,ge,wd.regs,gc,gb]; exact pos
  · rw [gu,gg,gr,ge,wd.regs,gc,gb,wa.regs]; exact p.strings
  · rw [gu,gg,gr]; rfl
  · rw [gu]; rfl
  · rw [gu,gg]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified
