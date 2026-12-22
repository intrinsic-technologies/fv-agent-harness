import Harness.Proofs.ProcessService.HighPartsFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v ancestor : X86.State σ} {i j k n pc obj addr stop : Nat} {x : Word}
  {P : Nat → Prop} {mode : Bool} {items : List Item} {f : Fields.Index}
  {tab : Table} {bs xs ys expected : Bytes}

variable [Separate σ] [StackModel σ]

theorem enter (h : Binary.Site partsCode s 0x472c) (args : Args s ancestor)
    (small : obj ≤ 65536) (arg : dword s 7 = BitVec.ofNat 32 obj) (safe : SafeReturn (stackTop s)) :
    ∃ t, Setup s t ancestor (if obj = 0 then 0x4784 else 0x4744) ∧
      dword t 7 = BitVec.ofNat 32 obj ∧ gpr t 6 = gpr s 6 ∧ gpr t 3 = gpr s 2 := by
  obtain ⟨a,pa,bp⟩ := partsSave (savedLayout args.room args.loaded args.target partsFound) h
  obtain ⟨b,hb,gb⟩ := x4739 (CertCursor.start pa.toSite)
  obtain ⟨c,hc,gc⟩ := x473d hb
  obtain ⟨d,hd,gd,fd⟩ := x4740 hc
  obtain ⟨t,ht,gt⟩ := x4742 hd
  have arg' : dword c 7 = BitVec.ofNat 32 obj := by
    rw [dword,gc,gb]; change (gpr a 7).setWidth 32 = _
    rw [pa.keep 7 (by decide) (by decide)]; exact arg
  rw [fd,arg',show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
    Fields.beq32 (by omega) (by decide)] at ht
  have pt : Setup s t ancestor (if obj == 0 then 0x4784 else 0x4744) := by
    refine ⟨⟨⟨args,ht.ready,ht.rip,h.wide,pa.path.path.join ht.path,?_,?_,?_⟩,safe,pa.cert.join ht.cert⟩,?_⟩
    · rw [ht.mem,pa.mem]; exact Changed.refl
    · rw [gt,gd,gc,gb]; exact bp
    · change gpr t 4 = _
      rw [gt,gd,gc,gb]
      change stackPtr a - 104 = _
      rw [pa.sp]
    · rw [ht.mem,pa.mem]
      exact (changeSaved args.room 6 (by decide)).widen (by unfold Spills; intros; omega)
  simp only [beq_iff_eq] at pt
  exact ⟨t,pt,by rw [dword,gt,gd]; exact arg',by rw [gt,gd,gc,gb]; exact pa.keep 6 (by decide) (by decide),
    by rw [gt,gd,gc,gb]; exact pa.keep 2 (by decide) (by decide)⟩

structure ArrayStart (s t ancestor : X86.State σ) (obj : Nat) (mode : Bool) : Prop
    extends Setup s t ancestor (if mode then 0x476b else 0x4793) where
  index : dword t 12 = BitVec.ofNat 32 obj
  base : gpr t 13 = values
  ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0
  label : gpr t 14 = gpr s 6
  zero : dword t 15 = 0
  offset : gpr t 0 = rowIndex obj

theorem missing (p : Setup s t ancestor 0x4784)
    (ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0)
    (batch : Batch ancestor s.external items) :
    ∃ u, Result s u ancestor (if mode then none else some items) := by
  obtain ⟨a,ha,ga⟩ := x4784 (CertCursor.start p.site)
  rw [BitVec.xor_self] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4787 ha
  obtain ⟨c,hc,gc⟩ := x478a hb
  obtain ⟨d,hd,gd⟩ := x478e hc
  have loc : gpr a 3 = if mode then frameAt ancestor 480 else 0 := by rw [ga]; exact ptr
  rw [fb,loc,gb,ga] at gc
  have pd := p.later hd (by rw [gd,gc]; rfl) (by rw [gd,gc]; rfl)
  cases mode
  · obtain ⟨u,r,eq,walk⟩ := finish (val := 1) pd.toAnchor (by rw [dword,gd,gc]; change (mergeGPR 8 1 0).setWidth 32 = 1; decide)
    exact ⟨u,⟨r,eq.symm ▸ pd.batch batch⟩,walk⟩
  · rw [ite_eq_left (show true = true from rfl),beq_eq_false_iff_ne.mpr p.args.batchNonzero] at gc
    obtain ⟨u,r,_,walk⟩ := finish (val := 0) pd.toAnchor (by rw [dword,gd,gc]; change (mergeGPR 8 0 0).setWidth 32 = 0; decide)
    exact ⟨u,r,walk⟩

theorem array (p : Setup s t ancestor 0x4744)
    (idx : dword t 7 = BitVec.ofNat 32 obj) (arg : gpr t 6 = gpr s 6)
    (ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0)
    (h : Contains s.external tab) (pos : 0 < obj) (range : obj < tab.limit) :
    if (tab.row obj).kind = 2 then ∃ u, ArrayStart s u ancestor obj mode else Reject s ancestor := by
  have row := h.link obj pos range
  have := row.small
  have := h.bound
  have small : obj ≤ 65536 := by omega
  obtain ⟨a,ha,ga⟩ := x4744 (CertCursor.start p.site)
  rw [idx,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4747 ha
  have idx' : dword a 7 = BitVec.ofNat 32 obj := by rw [dword,ga]; exact idx
  rw [idx',u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := x4749 hb
  have val : gpr b 0 = BitVec.ofNat 64 obj := by rw [gb]; rfl
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  obtain ⟨d,hd,gd⟩ := x474d hc
  obtain ⟨e,he,ge⟩ := x4754 hd
  rw [BitVec.xor_self] at ge
  have pe := p.later he (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  have loc : gpr e 13 + (gpr e 0 <<< (2 : Nat)) + 0 = cell obj 0 := by rw [ge,gd,gc]; rfl
  obtain ⟨f,hf,gf,ff⟩ := x4757 (CertCursor.start pe.site)
    (pe.loaded.read (loc.symm ▸ cell_area small (by decide)))
  rw [loc,pe.table small (by decide),show memLoad _ _ 32 = _ from row.tag,
    show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,Fields.beq32 (by omega) (by decide)] at ff
  obtain ⟨r,hr,gr⟩ := x475d hf
  rw [ff] at hr
  have pr := pe.later hr (by rw [gr,gf]) (by rw [gr,gf])
  have zero : dword r 15 = 0 := by rw [dword,gr,gf,ge]; rfl
  split
  · next arr =>
    rw [beq_iff_eq.mpr arr] at pr
    obtain ⟨z,hz,gz⟩ := x4763 (CertCursor.start pr.site)
    obtain ⟨y,hy,gy,fy⟩ := x4766 hz
    obtain ⟨u,hu,gu⟩ := x4769 hy
    have sptr : gpr z 3 = if mode then frameAt ancestor 480 else 0 := by
      rw [gz,gr,gf,ge,gd,gc,gb,ga]; exact ptr
    rw [fy,sptr] at hu
    have pu := pr.later hu (by rw [gu,gy,gz]; rfl) (by rw [gu,gy,gz]; rfl)
    refine ⟨u,?_,?_,?_,?_,?_,?_,?_⟩
    · cases mode
      · exact pu
      · rw [ite_eq_left (show true = true from rfl),beq_eq_false_iff_ne.mpr p.args.batchNonzero] at pu
        exact pu
    · rw [dword,gu,gy,gz,gr,gf,ge,gd,gc,gb,ga]; exact u32_narrow
    · rw [gu,gy,gz,gr,gf,ge,gd]; rfl
    · rw [gu,gy]; exact sptr
    · rw [gu,gy,gz,gr,gf,ge,gd,gc,gb,ga]; exact arg
    · rw [dword,gu,gy,gz]; exact zero
    · rw [gu,gy,gz,gr,gf,ge,gd,gc]; rfl
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr bad] at pr
    obtain ⟨u,r,_,walk⟩ := finish pr.toAnchor zero
    exact ⟨u,r,walk⟩

structure Masked (s t ancestor : X86.State σ) (obj stop : Nat) (mode : Bool) : Prop
    extends Setup s t ancestor 0x47a2 where
  index : dword t 12 = BitVec.ofNat 32 (obj+1)
  limit : dword t 1 = BitVec.ofNat 32 stop
  base : gpr t 13 = values
  ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0
  label : gpr t 14 = gpr s 6
  offset : gpr t 0 = rowIndex obj
  mask : memLoad t.external (frameAt s 44) 32 = forbidden mode

theorem prepare (p : ArrayStart s t ancestor obj mode)
    (small : obj ≤ 65536) (bound : stop ≤ 65537)
    (endRow : field32 s.external (cell obj 4) stop) :
    if mode = true ∧ obj+1 = stop then Reject s ancestor else
      ∃ u, Masked s u ancestor obj stop mode := by
  have loc : gpr t 13 + (gpr t 0 <<< (2 : Nat)) + 4 = cell obj 4 := by
    rw [p.base,p.offset]; rfl
  have inc : dword t 12 + 1 = BitVec.ofNat 32 (obj+1) := by
    rw [p.index]; exact (BitVec.ofNat_add obj 1).symm
  cases mode
  · rw [ite_eq_right (fun h => Bool.false_ne_true h.1)]
    obtain ⟨a,ha,ga⟩ := x4793 (CertCursor.start p.site) (p.loaded.read (loc.symm ▸ cell_area small (by decide)))
    rw [loc,p.table small (by decide),show memLoad _ _ 32 = _ from endRow] at ga
    obtain ⟨b,hb,gb⟩ := x4798 ha
    have inc' : dword a 12 + 1 = BitVec.ofNat 32 (obj+1) := by rw [dword,ga]; exact inc
    rw [inc'] at gb
    have pb := p.toSetup.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
    obtain ⟨u,wu⟩ := x479b pb.site (pb.localWrite 44 (by decide) (by decide))
    rw [pb.frame 44] at wu
    obtain ⟨pu,_,mem⟩ := pb.store wu (by decide) (by decide) (by decide) (by decide)
    refine ⟨u,pu,?_,?_,?_,?_,?_,?_,mem⟩
    · rw [dword,wu.regs,gb]; exact low32 _
    · rw [dword,wu.regs,gb,ga]; exact low32 _
    · rw [wu.regs,gb,ga]; exact p.base
    · rw [wu.regs,gb,ga]; exact p.ptr
    · rw [wu.regs,gb,ga]; exact p.label
    · rw [wu.regs,gb,ga]; exact p.offset
  · obtain ⟨a,ha,ga⟩ := x476b (CertCursor.start p.site)
    rw [inc] at ga
    have pa := p.toSetup.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
    have loc' : gpr a 13 + (gpr a 0 <<< (2 : Nat)) + 4 = cell obj 4 := by rw [ga]; exact loc
    obtain ⟨b,hb,gb⟩ := x476e (CertCursor.start pa.site) (pa.loaded.read (loc'.symm ▸ cell_area small (by decide)))
    rw [loc',pa.table small (by decide),show memLoad _ _ 32 = _ from endRow] at gb
    have pb := pa.later hb (by rw [gb]; rfl) (by rw [gb]; rfl)
    obtain ⟨c,wc⟩ := x4773 pb.site (pb.localWrite 44 (by decide) (by decide))
    rw [pb.frame 44] at wc
    obtain ⟨pc,_,mem⟩ := pb.store wc (by decide) (by decide) (by decide) (by decide)
    obtain ⟨d,hd,gd,fd⟩ := x477a (CertCursor.start pc.site)
    obtain ⟨u,hu,gu⟩ := x477d hd
    have idx : dword c 12 = BitVec.ofNat 32 (obj+1) := by rw [dword,wc.regs,gb,ga]; exact low32 _
    have limit : dword c 1 = BitVec.ofNat 32 stop := by rw [dword,wc.regs,gb]; exact low32 _
    rw [fd,idx,limit,Fields.beq32 (by omega) (by omega)] at hu
    split
    · next empty =>
      rw [beq_iff_eq.mpr empty.2] at hu
      obtain ⟨r,hr,gr⟩ := x477f hu
      have pr := pc.later hr (by rw [gr,gu,gd]) (by rw [gr,gu,gd])
      obtain ⟨z,res,_,walk⟩ := finish (val := 0) pr.toAnchor
        (by rw [dword,gr,gu,gd,wc.regs,gb,ga]; exact p.zero)
      exact ⟨z,res,walk⟩
    · next nonempty =>
      rw [beq_eq_false_iff_ne.mpr (fun e => nonempty ⟨rfl,e⟩)] at hu
      have pu := pc.later hu (by rw [gu,gd]) (by rw [gu,gd])
      refine ⟨u,pu,?_,?_,?_,?_,?_,?_,hu.mem.symm ▸ mem⟩
      · rw [dword,gu,gd]; exact idx
      · rw [dword,gu,gd]; exact limit
      · rw [gu,gd,wc.regs,gb,ga]; exact p.base
      · rw [gu,gd,wc.regs,gb,ga]; exact p.ptr
      · rw [gu,gd,wc.regs,gb,ga]; exact p.label
      · rw [gu,gd,wc.regs,gb,ga]; exact p.offset

theorem first (p : Masked s t ancestor obj stop mode) (small : obj ≤ 65536) (bound : stop ≤ 65537)
    (batch : Batch ancestor s.external items) :
    if obj+1 < stop then ∃ u, Active s u ancestor 0x47cb obj (obj+1) mode items
    else ∃ u, Result s u ancestor (some items) := by
  obtain ⟨a,ha,ga⟩ := x47a2 (CertCursor.start p.site)
  obtain ⟨b,hb,gb,fb⟩ := x47a8 ha
  obtain ⟨c,hc,gc⟩ := x47ab hb
  have idx : dword a 12 = BitVec.ofNat 32 (obj+1) := by rw [dword,ga]; exact p.index
  have limit : dword a 1 = BitVec.ofNat 32 stop := by rw [dword,ga]; exact p.limit
  rw [fb,idx,limit,u32_nat (by omega),u32_nat (by omega)] at hc
  have pc := p.toSetup.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  split
  · next valid =>
    rw [decide_eq_true valid] at pc
    obtain ⟨d,hd,gd⟩ := x47b1 (CertCursor.start pc.site)
    obtain ⟨e,he,ge⟩ := x47b9 hd
    have pe := pc.later he (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
    have addr : gpr e 0 = cell obj 4 := by
      rw [ge,gd,gc,gb,ga]
      change (gpr t 0 <<< (2 : Nat)) + 4 + gpr t 13 = _
      rw [p.offset,p.base,BitVec.add_comm,← BitVec.add_assoc]
      rfl
    obtain ⟨r,wr⟩ := x47bc pe.site (pe.localWrite 56 (by decide) (by decide))
    rw [pe.frame 56,addr] at wr
    obtain ⟨pr,dr,mem⟩ := pe.store wr (by decide) (by decide) (by decide) (by decide)
    obtain ⟨g,hg,gg⟩ := x47c0 (CertCursor.start pr.site)
    rw [BitVec.xor_self] at gg
    obtain ⟨y,hy,gy,fy⟩ := x47c2 hg
    obtain ⟨z,hz,gz⟩ := x47c5 hy
    have ptr : gpr g 3 = if mode then frameAt ancestor 480 else 0 := by
      rw [gg,wr.regs,ge,gd,gc,gb,ga]; exact p.ptr
    rw [fy,ptr,gy,gg] at gz
    have pz := pr.later hz (by rw [gz]; rfl) (by rw [gz]; rfl)
    have flag : dword z 0 = allowEmpty mode := by
      rw [dword,gz]
      cases mode
      · change (mergeGPR 8 1 0).setWidth 32 = 1; decide
      · rw [ite_eq_left (show true = true from rfl),beq_eq_false_iff_ne.mpr p.args.batchNonzero]
        change (mergeGPR 8 0 0).setWidth 32 = 0; decide
    obtain ⟨u,wu⟩ := x47c8 pz.site (pz.localWrite 48 (by decide) (by decide))
    rw [pz.frame 48,flag] at wu
    obtain ⟨pu,du,empty⟩ := pz.store wu (by decide) (by decide) (by decide) (by decide)
    have := p.args.depth
    have := p.args.room.2
    have := p.args.localNat 44 (by decide)
    have := p.args.localNat 48 (by decide)
    have := p.args.localNat 56 (by decide)
    refine ⟨u,pu.toAnchor,?_,?_,?_,?_,?_,?_,empty,?_,pu.batch batch⟩
    · rw [dword,wu.regs,gz,wr.regs,ge,gd,gc,gb]; exact idx
    · rw [wu.regs,gz,wr.regs,ge,gd,gc,gb,ga]; exact p.base
    · rw [wu.regs,gz,wr.regs,ge,gd,gc,gb,ga]; exact p.ptr
    · rw [wu.regs,gz,wr.regs,ge,gd,gc,gb,ga]; exact p.label
    · rw [dword,wu.regs,gz,wr.regs,ge,gd,gc,gb,ga]; rfl
    · rw [du.load _ _ (by omega) (by unfold SpanAt; intros; omega),hz.mem,
        dr.load _ _ (by omega) (by unfold SpanAt; intros; omega),he.mem,hc.mem,p.mask]
    · rw [du.load _ _ (by omega) (by unfold SpanAt; intros; omega),hz.mem,mem]
  · next empty =>
    rw [decide_eq_false empty] at pc
    obtain ⟨u,r,eq,walk⟩ := finish (val := 1) pc.toAnchor (by rw [dword,gc,gb,ga]; rfl)
    exact ⟨u,⟨r,eq.symm ▸ pc.batch batch⟩,walk⟩

theorem advance (p : Active s t ancestor 0x4886 obj i mode items)
    (h : Contains s.external tab) (valid : 0 < obj) (lower : obj < i) (lt : i < (tab.row obj).next)
    (range : obj < tab.limit) :
    if (tab.row i).next < (tab.row obj).next then
      ∃ u, Active s u ancestor 0x47cb obj (tab.row i).next mode items
    else ∃ u, Result s u ancestor (some items) := by
  have := h.bound
  have := h.top obj valid range
  have objRow := h.link obj valid range
  have row := h.link i (by omega) (by omega)
  have := row.bound
  have small : i ≤ 65536 := by omega
  obtain ⟨a,ha,ga⟩ := x4886 (CertCursor.start p.site)
  rw [p.index,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4889 ha
  have val : gpr a 0 = BitVec.ofNat 64 i := by rw [ga]; rfl
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.later hb (by rw [gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb,ga]; rfl))
  have addr : gpr b 13 + (gpr b 0 <<< (2 : Nat)) + 4 = cell i 4 := by rw [pb.base,gb]; rfl
  obtain ⟨c,hc,gc⟩ := x488d (CertCursor.start pb.site)
    (pb.loaded.read (addr.symm ▸ cell_area small (by decide)))
  rw [addr,pb.toAnchor.table small (by decide),show memLoad _ _ 32 = _ from row.next] at gc
  have pc : Active s c ancestor 0x4892 obj (tab.row i).next mode items := by
    refine ⟨pb.toAnchor.later hc (by rw [gc]; rfl) (by rw [gc]; rfl),?_,?_,?_,?_,?_,
      hc.mem.symm ▸ pb.masks,hc.mem.symm ▸ pb.empties,hc.mem.symm ▸ pb.stop,hc.mem.symm ▸ pb.batch⟩
    · rw [dword,gc]; exact low32 _
    · rw [gc]; exact pb.base
    · rw [gc]; exact pb.ptr
    · rw [gc]; exact pb.label
    · rw [dword,gc]; exact pb.one
  obtain ⟨d,hd,gd⟩ := x4892 (CertCursor.start pc.site) (pc.localRead 56 (by decide))
  rw [pc.frame 56,pc.stop] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd]; rfl))
  have endAddr : gpr d 0 + 0 = cell obj 4 := by rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gd]; rfl
  have sm : obj ≤ 65536 := by omega
  obtain ⟨e,he,ge,fe⟩ := x4896 (CertCursor.start pd.site)
    (pd.loaded.read (endAddr.symm ▸ cell_area sm (by decide)))
  rw [endAddr,pd.toAnchor.table sm (by decide),show memLoad _ _ 32 = _ from objRow.next,
    pd.index,u32_nat (by omega),u32_nat (by omega)] at fe
  obtain ⟨r,hr,gr⟩ := x4899 he
  rw [fe] at hr
  split
  · next more =>
    rw [decide_eq_true more] at hr
    have pr := pd.later hr (by rw [gr,ge]) (by
      intro r hr
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gr,ge])
    exact ⟨r,pr⟩
  · next last =>
    rw [decide_eq_false last] at hr
    obtain ⟨u,hu,gu⟩ := x489f hr
    have pu := pd.later hu (by rw [gu,gr,ge]) (by
      intro r hr
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,gr,ge])
    obtain ⟨z,hz,mz,walk⟩ := finish pu.toAnchor pu.one
    exact ⟨z,⟨hz,mz.symm ▸ pu.batch⟩,walk⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
