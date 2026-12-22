import Harness.Proofs.ServiceDecodePartsPrepare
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

theorem first (p : Masked s t ancestor obj stop mode) (small : obj ≤ 65536) (bound : stop ≤ 65537)
    (batch : Batch ancestor s.external items) :
    if obj+1 < stop then ∃ u, Active s u ancestor 0x47cb obj (obj+1) mode items
    else ∃ u, Result s u ancestor (some items) := by
  obtain ⟨a,ha,ga⟩ := x47a2 p.site.start
  obtain ⟨b,hb,gb,fb⟩ := x47a8 ha
  obtain ⟨c,hc,gc⟩ := x47ab hb
  have idx : dword a 12 = BitVec.ofNat 32 (obj+1) := by rw [dword,ga]; exact p.index
  have limit : dword a 1 = BitVec.ofNat 32 stop := by rw [dword,ga]; exact p.limit
  rw [fb,idx,limit,u32_nat (by omega),u32_nat (by omega)] at hc
  have pc := p.toSetup.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  split
  · next valid =>
    rw [decide_eq_true valid] at pc
    obtain ⟨d,hd,gd⟩ := x47b1 pc.site.start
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
    obtain ⟨g,hg,gg⟩ := x47c0 pr.site.start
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
    refine ⟨u,pu.toAt,?_,?_,?_,?_,?_,?_,empty,?_,pu.batch batch⟩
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
    obtain ⟨u,r,eq⟩ := finish (val := 1) pc.toAt (by rw [dword,gc,gb,ga]; rfl)
    exact ⟨u,r,eq.symm ▸ pc.batch batch⟩

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
