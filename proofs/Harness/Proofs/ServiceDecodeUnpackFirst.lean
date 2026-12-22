import Harness.Proofs.ServiceDecodeUnpackStart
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

namespace Fields
variable {bits : BitVec 32} {ks : List Nat} {obj : Nat} {f : Index}
  {v : Member} {vs : List Member}

omit [Bindings] in
theorem successor32 (x : Word) :
    (x + 1).setWidth 32 = x.setWidth 32 + 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_setWidth]
  change ((x.toNat + 1) % 2^64) % 2^32 = (x.toNat % 2^32 + 1) % 2^32
  omega

variable [Separate σ] [StackModel σ]

theorem checkFirst (p : Initialized s t 0x443f obj)
    (root : Header s.external obj stop 1) (arg : dword s 7 = BitVec.ofNat 32 obj) :
    if obj+1 < stop then ∃ u, Initialized s u 0x4459 obj ∧ gpr u 6 = values ∧
      dword u 15 = BitVec.ofNat 32 (obj+1)
    else ∃ u, Result s u (some empty) := by
  have := root.step
  have := root.bound
  obtain ⟨a,ha,ga⟩ := x443f p.site.start
  have pa := p.toAt.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,hb,gb⟩ := x4446 pa.site.start (pa.localRead 56 (by decide))
  rw [pa.frame 56,ha.mem,p.object] at gb
  obtain ⟨c,hc,gc⟩ := x444a hb
  have plus : (gpr b 0 + 1).setWidth 32 = BitVec.ofNat 32 (obj+1) := by
    have first : (gpr b 0).setWidth 32 = BitVec.ofNat 32 obj := by rw [gb]; exact arg
    rw [successor32,first,BitVec.ofNat_add]; rfl
  rw [plus] at gc
  have pc := pa.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have addr : gpr c 6 + (gpr c 3 <<< (2 : Nat)) + 4 = cell obj 4 := by
    have offset : gpr c 3 = rowIndex obj := by rw [gc,gb,ga]; exact p.offset
    rw [offset,gc,gb,ga]; rfl
  obtain ⟨d,hd,gd,fd⟩ := x444e pc.site.start (pc.loaded.read (addr.symm ▸ cell_area (by omega) (by decide)))
  have idx : dword c 15 = BitVec.ofNat 32 (obj+1) := by rw [dword,gc]; exact low32 _
  rw [addr,pc.table (by omega) (by decide),show memLoad _ _ 32 = _ from root.next,idx,
    u32_nat (by omega),u32_nat (by omega)] at fd
  obtain ⟨e,he,ge⟩ := x4453 hd
  rw [fd] at he
  have pe := pc.later he (by rw [ge,gd]) (by rw [ge,gd])
  have mem := he.mem.trans (hc.mem.trans ha.mem)
  have zero : dword e 12 = 0 := by rw [dword,ge,gd,gc,gb,ga]; exact p.zero
  split
  · next more =>
    rw [decide_eq_true more] at pe
    refine ⟨e,⟨pe,mem.symm ▸ p.object,?_,?_,zero,mem.symm ▸ p.slots⟩,?_,?_⟩
    · rw [ge,gd,gc,gb,ga]; exact p.arg
    · rw [ge,gd,gc,gb,ga]; exact p.offset
    · rw [ge,gd,gc,gb,ga]; rfl
    · rw [dword,ge,gd]; exact idx
  · next done =>
    rw [decide_eq_false done] at pe
    obtain ⟨u,pu,mu⟩ := finish pe zero
    refine ⟨u,pu,?_⟩
    rw [mu,mem]; exact p.slots

omit [StackModel σ] in
theorem firstMember (p : Initialized s t 0x4459 obj) (base : gpr t 6 = values)
    (pos : dword t 15 = BitVec.ofNat 32 (obj+1)) :
    ∃ u, Outer s u 0x4473 obj (obj+1) empty := by
  obtain ⟨a,ha,ga⟩ := x4459 p.site.start
  rw [base,p.offset,show (0 : Word) = 0#64 from rfl,BitVec.add_zero] at ga
  obtain ⟨b,hb,gb⟩ := x445d ha
  have last : gpr a 0 + 4 = cell obj 4 := by rw [ga]; rfl
  rw [last] at gb
  have pb := p.toAt.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,wc⟩ := x4461 pb.site (pb.localWrite 80 (by decide))
  rw [pb.frame 80] at wc
  obtain ⟨pc,dc,endPtr⟩ := pb.store wc (by decide) (by decide)
  rw [hb.mem] at dc
  obtain ⟨d,hd,gd⟩ := x4465 pc.site.start
  rw [BitVec.xor_self] at gd
  obtain ⟨e,he,ge⟩ := x4468 hd
  have pe := pc.later he (by rw [ge,gd]; rfl) (by rw [ge,gd]; rfl)
  obtain ⟨u,wu⟩ := x446f pe.site (pe.localWrite 72 (by decide))
  rw [pe.frame 72] at wu
  obtain ⟨pu,du,output⟩ := pe.store wu (by decide) (by decide)
  rw [he.mem] at du
  have state : Saved s u.external obj empty := by
    refine ⟨?_,?_,?_,p.args.spillGrid du (by decide) (p.args.spillGrid dc (by decide) p.slots)⟩
    · rw [p.args.spillKeep du (by decide) (by decide) (by decide),
        p.args.spillKeep dc (by decide) (by decide) (by decide),p.object]
    · rw [output,ge,gd,wc.regs,gb,ga]; exact p.arg
    · rw [p.args.spillKeep du (by decide) (by decide) (by decide),endPtr,gb]; rfl
  refine ⟨u,⟨pu,?_,?_,?_⟩,state,?_⟩
  · rw [wu.regs,ge]; rfl
  · rw [wu.regs,ge,gd,wc.regs,gb,ga]; exact base
  · rw [dword,wu.regs,ge,gd]; rfl
  · rw [dword,wu.regs,ge,gd,wc.regs,gb,ga]; exact pos

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
