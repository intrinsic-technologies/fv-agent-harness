import Harness.Proofs.ServiceDecodeUnpackLoop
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

structure Start (s t : X86.State σ) (obj : Nat) : Prop extends At s t 0x442a where
  object : memLoad t.external (frameAt s 56) 64 = gpr s 7
  arg : gpr t 6 = gpr s 6
  offset : gpr t 3 = rowIndex obj

structure Initialized (s t : X86.State σ) (pc obj : Nat) : Prop extends At s t pc where
  object : memLoad t.external (frameAt s 56) 64 = gpr s 7
  arg : gpr t 13 = gpr s 6
  offset : gpr t 3 = rowIndex obj
  zero : dword t 12 = 0
  slots : Grid t.external (gpr s 6) empty

variable [Separate σ] [StackModel σ]

theorem start (h : Binary.Site unpackCode s 0x43fb) (args : Args s)
    (small : obj ≤ 65536) (arg : dword s 7 = BitVec.ofNat 32 obj)
    (tag : field32 s.external (cell obj 0) n) (bound : n < 32) :
    if n = 1 then ∃ t, Start s t obj else ∃ t, Result s t none := by
  obtain ⟨a,pa,bp⟩ := unpackSave (savedLayout args.room args.loaded args.target unpackFound) h
  obtain ⟨b,hb,gb⟩ := x4408 pa.toSite.start
  have pb : At s b 0x440c := by
    refine ⟨args,hb.ready,hb.rip,h.wide,pa.path.path.join hb.path,?_,?_,?_⟩
    · rw [hb.mem,pa.mem]; exact Changed.refl
    · rw [gb]; exact bp
    · change gpr b 4 = _
      rw [gb]
      change stackPtr a - 40 = _
      rw [pa.sp]
  obtain ⟨c,wc⟩ := x440c pb.site (pb.localWrite 56 (by decide))
  have idx : gpr b 7 = gpr s 7 := by rw [gb]; exact pa.keep 7 (by decide) (by decide)
  rw [pb.frame 56,idx] at wc
  obtain ⟨pc,_,mem⟩ := pb.store wc (by decide) (by decide)
  obtain ⟨d,hd,gd⟩ := x4410 pc.site.start
  have input : dword c 7 = BitVec.ofNat 32 obj := by rw [dword,wc.regs,idx]; exact arg
  rw [input,u32_widen (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x4412 hd
  have pos : gpr d 0 = BitVec.ofNat 64 obj := by rw [gd]; rfl
  rw [pos,show (0 : Word) = 0#64 from rfl,rowAddress] at ge
  obtain ⟨r,hr,gr⟩ := x4416 he
  obtain ⟨g,hg,gg⟩ := x441d hr
  rw [BitVec.xor_self] at gg
  have pg := pc.later hg (by rw [gg,gr,ge,gd]; rfl) (by rw [gg,gr,ge,gd]; rfl)
  have addr : gpr g 0 + (gpr g 3 <<< (2 : Nat)) + 0 = cell obj 0 := by
    rw [gg,gr,ge]; rfl
  obtain ⟨y,hy,gy,fy⟩ := x4420 pg.site.start (pg.loaded.read (addr.symm ▸ cell_area small (by decide)))
  rw [addr,pg.table small (by decide),show memLoad _ _ 32 = _ from tag,
    show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,beq32 (by omega) (by decide)] at fy
  obtain ⟨t,ht,gt⟩ := x4424 hy
  rw [fy] at ht
  have pt := pg.later ht (by rw [gt,gy]) (by rw [gt,gy])
  split
  · next isObj =>
    rw [beq_iff_eq.mpr isObj] at pt
    refine ⟨t,pt,?_,?_,?_⟩
    · rw [ht.mem,hg.mem,mem]
    · rw [gt,gy,gg,gr,ge,gd,wc.regs,gb]; exact pa.keep 6 (by decide) (by decide)
    · rw [gt,gy,gg,gr,ge]; rfl
  · next notObj =>
    rw [beq_eq_false_iff_ne.mpr notObj] at pt
    obtain ⟨u,pu,_⟩ := finish (val := 0) pt (by rw [dword,gt,gy,gg]; rfl)
    exact ⟨u,pu⟩

theorem initFields (p : Start s t obj) : ∃ u, Initialized s u 0x443f obj := by
  obtain ⟨a,ha,ga⟩ := x442a p.site.start
  rw [p.arg] at ga
  obtain ⟨b,hb,gb⟩ := x442d ha
  rw [BitVec.xor_self] at gb
  obtain ⟨c,hc,gc⟩ := x4430 hb
  obtain ⟨d,hd,gd⟩ := x4435 hc
  obtain ⟨e,he,ge⟩ := x4438 hd
  rw [BitVec.xor_self] at ge
  have pe := p.toAt.later he (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  obtain ⟨u,pu,bytes,du,keep⟩ := pe.memset
    (by rw [ge,gd,gc,gb,ga]; exact p.arg) (by rw [ge]; rfl) (by rw [ge,gd,gc]; rfl)
  rw [he.mem] at du
  refine ⟨u,pu,?_,?_,?_,?_,Grid.zero bytes⟩
  · have := p.args.localNat 56 (by decide)
    have := p.args.depth
    have := p.args.above
    have := p.args.top
    exact (du.load _ _ (by omega) (by unfold SpanAt nested; intros; omega)).trans p.object
  · rw [keep 13 (by decide),ge,gd,gc,gb,ga]; rfl
  · rw [keep 3 (by decide),ge,gd,gc,gb,ga]; exact p.offset
  · rw [dword,keep 12 (by decide),ge,gd,gc,gb]; rfl

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
