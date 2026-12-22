import Harness.Proofs.ServiceDecodePartsArray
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

structure Masked (s t ancestor : X86.State σ) (obj stop : Nat) (mode : Bool) : Prop
    extends Setup s t ancestor 0x47a2 where
  index : dword t 12 = BitVec.ofNat 32 (obj+1)
  limit : dword t 1 = BitVec.ofNat 32 stop
  base : gpr t 13 = values
  ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0
  label : gpr t 14 = gpr s 6
  offset : gpr t 0 = rowIndex obj
  mask : memLoad t.external (frameAt s 44) 32 = forbidden mode

variable [Separate σ] [StackModel σ]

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
    obtain ⟨a,ha,ga⟩ := x4793 p.site.start (p.loaded.read (loc.symm ▸ cell_area small (by decide)))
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
  · obtain ⟨a,ha,ga⟩ := x476b p.site.start
    rw [inc] at ga
    have pa := p.toSetup.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
    have loc' : gpr a 13 + (gpr a 0 <<< (2 : Nat)) + 4 = cell obj 4 := by rw [ga]; exact loc
    obtain ⟨b,hb,gb⟩ := x476e pa.site.start (pa.loaded.read (loc'.symm ▸ cell_area small (by decide)))
    rw [loc',pa.table small (by decide),show memLoad _ _ 32 = _ from endRow] at gb
    have pb := pa.later hb (by rw [gb]; rfl) (by rw [gb]; rfl)
    obtain ⟨c,wc⟩ := x4773 pb.site (pb.localWrite 44 (by decide) (by decide))
    rw [pb.frame 44] at wc
    obtain ⟨pc,_,mem⟩ := pb.store wc (by decide) (by decide) (by decide) (by decide)
    obtain ⟨d,hd,gd,fd⟩ := x477a pc.site.start
    obtain ⟨u,hu,gu⟩ := x477d hd
    have idx : dword c 12 = BitVec.ofNat 32 (obj+1) := by rw [dword,wc.regs,gb,ga]; exact low32 _
    have limit : dword c 1 = BitVec.ofNat 32 stop := by rw [dword,wc.regs,gb]; exact low32 _
    rw [fd,idx,limit,Fields.beq32 (by omega) (by omega)] at hu
    split
    · next empty =>
      rw [beq_iff_eq.mpr empty.2] at hu
      obtain ⟨r,hr,gr⟩ := x477f hu
      have pr := pc.later hr (by rw [gr,gu,gd]) (by rw [gr,gu,gd])
      obtain ⟨z,res,_⟩ := finish (val := 0) pr.toAt
        (by rw [dword,gr,gu,gd,wc.regs,gb,ga]; exact p.zero)
      exact ⟨z,res⟩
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

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
