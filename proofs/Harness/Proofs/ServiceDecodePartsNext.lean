import Harness.Proofs.ServiceDecodePartsAdd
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
  obtain ⟨a,ha,ga⟩ := x4886 p.site.start
  rw [p.index,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4889 ha
  have val : gpr a 0 = BitVec.ofNat 64 i := by rw [ga]; rfl
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gb
  have pb := p.later hb (by rw [gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb,ga]; rfl))
  have addr : gpr b 13 + (gpr b 0 <<< (2 : Nat)) + 4 = cell i 4 := by rw [pb.base,gb]; rfl
  obtain ⟨c,hc,gc⟩ := x488d pb.site.start
    (pb.loaded.read (addr.symm ▸ cell_area small (by decide)))
  rw [addr,pb.toAt.table small (by decide),show memLoad _ _ 32 = _ from row.next] at gc
  have pc : Active s c ancestor 0x4892 obj (tab.row i).next mode items := by
    refine ⟨pb.toAt.later hc (by rw [gc]; rfl) (by rw [gc]; rfl),?_,?_,?_,?_,?_,
      hc.mem.symm ▸ pb.masks,hc.mem.symm ▸ pb.empties,hc.mem.symm ▸ pb.stop,hc.mem.symm ▸ pb.batch⟩
    · rw [dword,gc]; exact low32 _
    · rw [gc]; exact pb.base
    · rw [gc]; exact pb.ptr
    · rw [gc]; exact pb.label
    · rw [dword,gc]; exact pb.one
  obtain ⟨d,hd,gd⟩ := x4892 pc.site.start (pc.localRead 56 (by decide))
  rw [pc.frame 56,pc.stop] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd]; rfl))
  have endAddr : gpr d 0 + 0 = cell obj 4 := by rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gd]; rfl
  have sm : obj ≤ 65536 := by omega
  obtain ⟨e,he,ge,fe⟩ := x4896 pd.site.start
    (pd.loaded.read (endAddr.symm ▸ cell_area sm (by decide)))
  rw [endAddr,pd.toAt.table sm (by decide),show memLoad _ _ 32 = _ from objRow.next,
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
    obtain ⟨z,hz,mz⟩ := finish pu.toAt pu.one
    exact ⟨z,hz,mz.symm ▸ pu.batch⟩

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
