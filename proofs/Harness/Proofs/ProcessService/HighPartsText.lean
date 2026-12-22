import Harness.Proofs.ProcessService.HighPartsFrame
import Harness.Proofs.ProcessService.HighLabelInvoke
import Harness.Proofs.HighStrcmpInvoke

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

theorem compareType (cmp : HighStrcmp) (p : Checked s t ancestor 0x47fe obj i mode items f)
    (str : StringRow s.external j bs) (offset : gpr t 0 = rowIndex j)
    (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr) :
    if bs = expected then ∃ u, Checked s u ancestor 0x481d obj i mode items f
    else Reject s ancestor := by
  have loc : gpr t 13 + (gpr t 0 <<< (2 : Nat)) + 12 = cell j 12 := by
    rw [p.base,offset]; rfl
  obtain ⟨l,hl,field,src⟩ := (str.transport p.total p.away).source
  obtain ⟨a,ha,ga⟩ := x47fe (CertCursor.start p.site)
    (p.loaded.read (loc.symm ▸ cell_area str.small (by decide)))
  rw [loc,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4803 ha
  obtain ⟨c,hc,gc⟩ := x480a hb
  have arg : gpr b 7 + gpr b 0 = bump decoded l := by rw [BitVec.add_comm,gb,ga]; rfl
  rw [arg] at gc
  obtain ⟨d,hd,gd⟩ := x480d hc
  have pd := p.later hd (by rw [gd,gc,gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb,ga]; rfl))
  obtain ⟨e,w,call⟩ := x4810 pd.site pd.pushRoom
  have callSite := pd.invoke w (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,x,back,delta,eq,walk⟩ := callSite.certStrcmp (xs := bs) cmp call
    (by rw [hd.mem,gd,gc]; exact src) name (by rw [gd,gc,gb,ga]; exact p.label.trans ptr)
  have := pd.spNat
  have := p.args.depth
  have ch := delta.widen (Q := nested s) (by unfold Spills nested; intros; omega)
  have pr := pd.resume (pd.toAnchor.afterNested back ch walk) back.saved ch
  obtain ⟨g,hg,gg,fg⟩ := x4815 (CertCursor.start pr.site)
  obtain ⟨u,hu,gu⟩ := x4817 hg
  rw [fg] at hu
  have pu := pr.later hu (by rw [gu,gg]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,gg])
  split
  · next same => rw [eq.mpr same,beq_self_eq_true] at pu; exact ⟨u,pu⟩
  · next ne =>
    rw [beq_eq_false_iff_ne.mpr (fun h => ne (eq.mp h))] at pu
    exact reject pu.toAnchor

theorem checkType (cmp : HighStrcmp) (p : Checked s t ancestor 0x47eb obj i mode items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit)
    (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr) :
    if (tab.row (f.get 9)).string = some expected then
      ∃ u, Checked s u ancestor 0x481d obj i mode items f
    else Reject s ancestor := by
  have := h.bound
  have := bounds 9
  have small : f.get 9 ≤ 65536 := by omega
  have index := p.args.field p.fields (k := 9) (l := 108) (by decide) (by decide)
  obtain ⟨a,ha,ga⟩ := x47eb (CertCursor.start p.site) (p.read32 108 (by decide))
  rw [p.frame 108,show memLoad _ _ 32 = _ from index,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x47ee ha
  have pos : gpr a 0 = BitVec.ofNat 64 (f.get 9) := by rw [ga]; rfl
  rw [pos,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.later hb (by rw [gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb,ga]; rfl))
  have loc : gpr b 13 + (gpr b 0 <<< (2 : Nat)) + 0 = cell (f.get 9) 0 := by
    rw [pb.base,gb]; rfl
  obtain ⟨c,hc,gc,fc⟩ := x47f2 (CertCursor.start pb.site)
    (pb.loaded.read (loc.symm ▸ cell_area small (by decide)))
  obtain ⟨d,hd,gd⟩ := x47f8 hc
  rw [fc,loc,pb.toAnchor.table small (by decide)] at hd
  have pd := pb.later hd (by rw [gd,gc]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gd,gc])
  generalize eq : (tab.row (f.get 9)).string = val
  have str := h.string _ (bounds 9)
  rw [eq] at str
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pd
    exact reject pd.toAnchor
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pd
    simpa only [Option.some.injEq] using compareType cmp pd data (by rw [gd,gc,gb]; rfl) name ptr

theorem checkText (label : Decode.Checked.HighLabel) (p : Checked s t ancestor 0x481d obj i mode items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit) :
    if textValid mode (tab.row (f.get 17)).string then
      ∃ u, Checked s u ancestor 0x4831 obj i mode items f
    else Reject s ancestor := by
  have := h.bound
  have := bounds 17
  have idx := p.args.field p.fields (k := 17) (l := 76) (by decide) (by decide)
  obtain ⟨a,ha,ga⟩ := x481d (CertCursor.start p.site) (p.read32 76 (by decide))
  rw [p.frame 76,show memLoad _ _ 32 = _ from idx] at ga
  obtain ⟨b,hb,gb⟩ := x4820 ha
  have pb := p.later hb (by rw [gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb,ga]; rfl))
  obtain ⟨c,hc,gc⟩ := x4825 (CertCursor.start pb.site) (pb.read32 48 (by decide))
  rw [pb.frame 48,pb.empties] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gc]; rfl))
  obtain ⟨d,w,call⟩ := x4828 pc.site pc.pushRoom
  have callSite := pc.invoke w (Nat.lt_of_lt_of_le (by decide) p.wide)
  have arg : dword c 7 = BitVec.ofNat 32 (f.get 17) := by rw [dword,gc,gb,ga]; exact low32 _
  obtain ⟨e,back,delta,walk⟩ := callSite.certLabel label call arg (by omega) ((h.move pc.total pc.away).string _ (bounds 17))
  have cap : (dword c 6).toNat = 1048576 := by rw [dword,gc,gb]; rfl
  have flag : dword c 2 = allowEmpty mode := by rw [dword,gc]; exact low32 _
  rw [cap,flag] at back
  have := pc.spNat
  have := p.args.depth
  have ch := delta.widen (Q := nested s) (by unfold Spills nested; intros; omega)
  have pe := pc.resume (pc.toAnchor.afterNested back ch walk) back.saved ch
  obtain ⟨r,hr,gr,fr⟩ := x482d (CertCursor.start pe.site)
  obtain ⟨u,hu,gu⟩ := x482f hr
  rw [fr,dword,back.result,validLabel] at hu
  have pu := pe.later hu (by rw [gu,gr]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,gr])
  cases eq : textValid mode (tab.row (f.get 17)).string with
  | true => rw [eq] at pu; exact ⟨u,pu⟩
  | false => rw [eq] at pu; exact reject pu.toAnchor

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
