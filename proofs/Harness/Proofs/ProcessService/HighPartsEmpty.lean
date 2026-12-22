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

omit [StackModel σ] in
theorem chooseMode (p : Checked s t ancestor 0x4831 obj i mode items f) :
    ∃ u, Checked s u ancestor (if mode then 0x4836 else 0x4886) obj i mode items f := by
  obtain ⟨a,ha,ga,fa⟩ := x4831 (CertCursor.start p.site)
  obtain ⟨u,hu,gu⟩ := x4834 ha
  rw [fa,p.ptr] at hu
  have pu := p.later hu (by rw [gu,ga]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,ga])
  cases mode
  · exact ⟨u,pu⟩
  · rw [ite_eq_left (show true = true from rfl),beq_eq_false_iff_ne.mpr p.args.batchNonzero] at pu
    exact ⟨u,pu⟩

theorem annotations (p : Checked s t ancestor 0x4836 obj i true items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit) :
    if emptyOptional tab (f.get 18) then ∃ u, Checked s u ancestor 0x4853 obj i true items f
    else Reject s ancestor := by
  let idx := f.get 18
  have lt : idx < tab.limit := bounds 18
  have := h.bound
  have small : idx ≤ 65536 := by omega
  have atField := p.args.field p.fields (k := 18) (l := 72) (by decide) (by decide)
  obtain ⟨a,ha,ga⟩ := x4836 (CertCursor.start p.site) (p.read32 72 (by decide))
  rw [p.frame 72,show memLoad _ _ 32 = BitVec.ofNat 32 idx from atField,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4839 ha
  obtain ⟨c,hc,gc⟩ := x483c hb
  have val : gpr a 0 = BitVec.ofNat 64 idx := by rw [ga]; rfl
  rw [fb,val] at hc
  have pc := p.later hc (by rw [gc,gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gc,gb,ga]; rfl))
  by_cases zero : idx = 0
  · rw [zero] at pc
    rw [ite_eq_left (show emptyOptional tab idx from .inl zero)]
    exact ⟨c,pc⟩
  have nz : BitVec.ofNat 64 idx ≠ 0 := by
    intro eq
    have e := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at e
    exact zero e
  rw [beq_eq_false_iff_ne.mpr nz] at pc
  obtain ⟨d,hd,gd⟩ := x483e (CertCursor.start pc.site)
  have idxc : gpr c 0 = BitVec.ofNat 64 idx := by rw [gc,gb,val]
  rw [idxc,show (0 : Word) = 0#64 from rfl,rowAddress] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd]; rfl))
  have addr : gpr d 13 + (gpr d 1 <<< (2 : Nat)) + 0 = cell idx 0 := by rw [pd.base,gd]; rfl
  obtain ⟨e,he,ge,fe⟩ := x4842 (CertCursor.start pd.site)
    (pd.loaded.read (addr.symm ▸ cell_area small (by decide)))
  have hdRow := h.link idx (by omega) lt
  have := hdRow.small
  have := hdRow.bound
  rw [addr,pd.toAnchor.table small (by decide),show memLoad _ _ 32 = _ from hdRow.tag,
    show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,Fields.beq32 (by omega) (by decide)] at fe
  obtain ⟨r,hr,gr⟩ := x4848 he
  rw [fe] at hr
  have pr := pd.later hr (by rw [gr,ge]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gr,ge])
  by_cases arr : (tab.row idx).kind = 2
  · rw [beq_iff_eq.mpr arr] at pr
    obtain ⟨g,hg,gg⟩ := x484a (CertCursor.start pr.site)
    have pos : dword r 0 = BitVec.ofNat 32 idx := by
      have prev : gpr r 0 = BitVec.ofNat 64 idx := by rw [gr,ge,gd]; exact idxc
      rw [dword,prev,u32_narrow]
    rw [pos,show BitVec.ofNat 32 idx + 1 = BitVec.ofNat 32 (idx+1) from (BitVec.ofNat_add idx 1).symm] at gg
    have pg := pr.later hg (by rw [gg]; rfl) (by
      intro r hr
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gg]; rfl))
    have loc : gpr g 13 + (gpr g 1 <<< (2 : Nat)) + 4 = cell idx 4 := by
      have off : gpr g 1 = rowIndex idx := by rw [gg,gr,ge,gd]; rfl
      rw [pg.base,off]; rfl
    obtain ⟨y,hy,gy,fy⟩ := x484c (CertCursor.start pg.site)
      (pg.loaded.read (loc.symm ▸ cell_area small (by decide)))
    have next : dword g 0 = BitVec.ofNat 32 (idx+1) := by rw [dword,gg]; exact low32 _
    rw [loc,pg.toAnchor.table small (by decide),show memLoad _ _ 32 = _ from hdRow.next,next,
      Fields.beq32 (by omega) (by omega)] at fy
    obtain ⟨u,hu,gu⟩ := x4851 hy
    rw [fy] at hu
    have pu := pg.later hu (by rw [gu,gy]) (by
      intro r hr
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,gy])
    split
    · next valid =>
      have eq := (valid.resolve_left zero).2
      rw [beq_iff_eq.mpr eq] at pu
      exact ⟨u,pu⟩
    · next invalid =>
      have ne : idx+1 ≠ (tab.row idx).next := fun eq => invalid (.inr ⟨arr,eq⟩)
      rw [beq_eq_false_iff_ne.mpr ne] at pu
      exact reject pu.toAnchor
  rw [beq_eq_false_iff_ne.mpr arr] at pr
  rw [ite_eq_right (fun valid => arr (valid.resolve_left zero).1)]
  exact reject pr.toAnchor

theorem logprobs (p : Checked s t ancestor 0x4853 obj i true items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit) :
    if emptyOptional tab (f.get 19) then ∃ u, Checked s u ancestor 0x4870 obj i true items f
    else Reject s ancestor := by
  let idx := f.get 19
  have lt : idx < tab.limit := bounds 19
  have := h.bound
  have small : idx ≤ 65536 := by omega
  have atField := p.args.field p.fields (k := 19) (l := 68) (by decide) (by decide)
  obtain ⟨a,ha,ga⟩ := x4853 (CertCursor.start p.site) (p.read32 68 (by decide))
  rw [p.frame 68,show memLoad _ _ 32 = BitVec.ofNat 32 idx from atField,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4856 ha
  obtain ⟨c,hc,gc⟩ := x4859 hb
  have val : gpr a 0 = BitVec.ofNat 64 idx := by rw [ga]; rfl
  rw [fb,val] at hc
  have pc := p.later hc (by rw [gc,gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gc,gb,ga]; rfl))
  by_cases zero : idx = 0
  · rw [zero] at pc
    rw [ite_eq_left (show emptyOptional tab idx from .inl zero)]
    exact ⟨c,pc⟩
  have nz : BitVec.ofNat 64 idx ≠ 0 := by
    intro eq
    have e := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at e
    exact zero e
  rw [beq_eq_false_iff_ne.mpr nz] at pc
  obtain ⟨d,hd,gd⟩ := x485b (CertCursor.start pc.site)
  have idxc : gpr c 0 = BitVec.ofNat 64 idx := by rw [gc,gb,val]
  rw [idxc,show (0 : Word) = 0#64 from rfl,rowAddress] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd]; rfl))
  have addr : gpr d 13 + (gpr d 1 <<< (2 : Nat)) + 0 = cell idx 0 := by rw [pd.base,gd]; rfl
  obtain ⟨e,he,ge,fe⟩ := x485f (CertCursor.start pd.site)
    (pd.loaded.read (addr.symm ▸ cell_area small (by decide)))
  have hdRow := h.link idx (by omega) lt
  have := hdRow.small
  have := hdRow.bound
  rw [addr,pd.toAnchor.table small (by decide),show memLoad _ _ 32 = _ from hdRow.tag,
    show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,Fields.beq32 (by omega) (by decide)] at fe
  obtain ⟨r,hr,gr⟩ := x4865 he
  rw [fe] at hr
  have pr := pd.later hr (by rw [gr,ge]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gr,ge])
  by_cases arr : (tab.row idx).kind = 2
  · rw [beq_iff_eq.mpr arr] at pr
    obtain ⟨g,hg,gg⟩ := x4867 (CertCursor.start pr.site)
    have pos : dword r 0 = BitVec.ofNat 32 idx := by
      have prev : gpr r 0 = BitVec.ofNat 64 idx := by rw [gr,ge,gd]; exact idxc
      rw [dword,prev,u32_narrow]
    rw [pos,show BitVec.ofNat 32 idx + 1 = BitVec.ofNat 32 (idx+1) from (BitVec.ofNat_add idx 1).symm] at gg
    have pg := pr.later hg (by rw [gg]; rfl) (by
      intro r hr
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gg]; rfl))
    have loc : gpr g 13 + (gpr g 1 <<< (2 : Nat)) + 4 = cell idx 4 := by
      have off : gpr g 1 = rowIndex idx := by rw [gg,gr,ge,gd]; rfl
      rw [pg.base,off]; rfl
    obtain ⟨y,hy,gy,fy⟩ := x4869 (CertCursor.start pg.site)
      (pg.loaded.read (loc.symm ▸ cell_area small (by decide)))
    have next : dword g 0 = BitVec.ofNat 32 (idx+1) := by rw [dword,gg]; exact low32 _
    rw [loc,pg.toAnchor.table small (by decide),show memLoad _ _ 32 = _ from hdRow.next,next,
      Fields.beq32 (by omega) (by omega)] at fy
    obtain ⟨u,hu,gu⟩ := x486e hy
    rw [fy] at hu
    have pu := pg.later hu (by rw [gu,gy]) (by
      intro r hr
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,gy])
    split
    · next valid =>
      have eq := (valid.resolve_left zero).2
      rw [beq_iff_eq.mpr eq] at pu
      exact ⟨u,pu⟩
    · next invalid =>
      have ne : idx+1 ≠ (tab.row idx).next := fun eq => invalid (.inr ⟨arr,eq⟩)
      rw [beq_eq_false_iff_ne.mpr ne] at pu
      exact reject pu.toAnchor
  rw [beq_eq_false_iff_ne.mpr arr] at pr
  rw [ite_eq_right (fun valid => arr (valid.resolve_left zero).1)]
  exact reject pr.toAnchor

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
