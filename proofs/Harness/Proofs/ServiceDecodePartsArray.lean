import Harness.Proofs.ServiceDecodePartsSetup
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

structure ArrayStart (s t ancestor : X86.State σ) (obj : Nat) (mode : Bool) : Prop
    extends Setup s t ancestor (if mode then 0x476b else 0x4793) where
  index : dword t 12 = BitVec.ofNat 32 obj
  base : gpr t 13 = values
  ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0
  label : gpr t 14 = gpr s 6
  zero : dword t 15 = 0
  offset : gpr t 0 = rowIndex obj

variable [Separate σ] [StackModel σ]

theorem missing (p : Setup s t ancestor 0x4784)
    (ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0)
    (batch : Batch ancestor s.external items) :
    ∃ u, Result s u ancestor (if mode then none else some items) := by
  obtain ⟨a,ha,ga⟩ := x4784 p.site.start
  rw [BitVec.xor_self] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4787 ha
  obtain ⟨c,hc,gc⟩ := x478a hb
  obtain ⟨d,hd,gd⟩ := x478e hc
  have loc : gpr a 3 = if mode then frameAt ancestor 480 else 0 := by rw [ga]; exact ptr
  rw [fb,loc,gb,ga] at gc
  have pd := p.later hd (by rw [gd,gc]; rfl) (by rw [gd,gc]; rfl)
  cases mode
  · obtain ⟨u,r,eq⟩ := finish (val := 1) pd.toAt (by rw [dword,gd,gc]; change (mergeGPR 8 1 0).setWidth 32 = 1; decide)
    exact ⟨u,r,eq.symm ▸ pd.batch batch⟩
  · rw [ite_eq_left (show true = true from rfl),beq_eq_false_iff_ne.mpr p.args.batchNonzero] at gc
    obtain ⟨u,r,_⟩ := finish (val := 0) pd.toAt (by rw [dword,gd,gc]; change (mergeGPR 8 0 0).setWidth 32 = 0; decide)
    exact ⟨u,r⟩

theorem array (p : Setup s t ancestor 0x4744)
    (idx : dword t 7 = BitVec.ofNat 32 obj) (arg : gpr t 6 = gpr s 6)
    (ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0)
    (h : Contains s.external tab) (pos : 0 < obj) (range : obj < tab.limit) :
    if (tab.row obj).kind = 2 then ∃ u, ArrayStart s u ancestor obj mode else Reject s ancestor := by
  have row := h.link obj pos range
  have := row.small
  have := h.bound
  have small : obj ≤ 65536 := by omega
  obtain ⟨a,ha,ga⟩ := x4744 p.site.start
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
  obtain ⟨f,hf,gf,ff⟩ := x4757 pe.site.start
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
    obtain ⟨z,hz,gz⟩ := x4763 pr.site.start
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
    obtain ⟨u,r,_⟩ := finish pr.toAt zero
    exact ⟨u,r⟩

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
