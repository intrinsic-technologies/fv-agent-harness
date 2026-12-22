import Harness.Proofs.ServiceDecodeInvokeStrings
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Parts
variable {mode : Bool} {obj addr : Nat} {f : Fields.Index} {expected : Bytes}
variable {tab : Table}

variable [Separate σ] [StackModel σ]

theorem compareType (p : Checked s t ancestor 0x47fe obj i mode items f)
    (str : StringRow s.external j bs) (offset : gpr t 0 = rowIndex j)
    (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr) :
    if bs = expected then ∃ u, Checked s u ancestor 0x481d obj i mode items f
    else Reject s ancestor := by
  have loc : gpr t 13 + (gpr t 0 <<< (2 : Nat)) + 12 = cell j 12 := by
    rw [p.base,offset]; rfl
  obtain ⟨l,hl,field,src⟩ := (str.transport p.total p.away).source
  obtain ⟨a,ha,ga⟩ := x47fe p.site.start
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
  obtain ⟨e,w⟩ := x4810 pd.site pd.pushRoom
  have callSite := pd.invoke w (Nat.lt_of_lt_of_le (by decide) p.wide)
  obtain ⟨r,x,back,delta,eq⟩ := callSite.strcmp (xs := bs)
    (by rw [hd.mem,gd,gc]; exact src) name (by rw [gd,gc,gb,ga]; exact p.label.trans ptr)
  have := pd.spNat
  have := p.args.depth
  have ch := delta.widen (Q := nested s) (by unfold Spills nested; intros; omega)
  have pr := pd.resume (pd.toAt.afterNested back ch) back.saved ch
  obtain ⟨g,hg,gg,fg⟩ := x4815 pr.site.start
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
    exact reject pu.toAt

theorem checkType (p : Checked s t ancestor 0x47eb obj i mode items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit)
    (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr) :
    if (tab.row (f.get 9)).string = some expected then
      ∃ u, Checked s u ancestor 0x481d obj i mode items f
    else Reject s ancestor := by
  have := h.bound
  have := bounds 9
  have small : f.get 9 ≤ 65536 := by omega
  have index := p.args.field p.fields (k := 9) (l := 108) (by decide) (by decide)
  obtain ⟨a,ha,ga⟩ := x47eb p.site.start (p.read32 108 (by decide))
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
  obtain ⟨c,hc,gc,fc⟩ := x47f2 pb.site.start
    (pb.loaded.read (loc.symm ▸ cell_area small (by decide)))
  obtain ⟨d,hd,gd⟩ := x47f8 hc
  rw [fc,loc,pb.toAt.table small (by decide)] at hd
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
    exact reject pd.toAt
  | string kind data =>
    rw [show memLoad _ _ 32 = _ from kind,show BitVec.ofNat 32 3 = (3 : BitVec 32) from rfl,
      beq_self_eq_true] at pd
    simpa only [Option.some.injEq] using compareType pd data (by rw [gd,gc,gb]; rfl) name ptr

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
