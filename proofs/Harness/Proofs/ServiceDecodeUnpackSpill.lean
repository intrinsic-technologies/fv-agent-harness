import Harness.Proofs.ServiceDecodeUnpackSelect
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

theorem Args.spillKeep (a : Args s) (d : Changed m m' (SpanAt (frameAt s k) 8))
    (hk : k ≤ 80) (hn : n ≤ 80) (sep : k+8 ≤ n ∨ n+8 ≤ k) :
    memLoad m' (frameAt s n) 64 = memLoad m (frameAt s n) 64 := by
  have := a.localNat k hk
  have := a.localNat n hn
  have := a.depth
  have := a.room.2
  exact d.load _ _ (by omega) (by unfold SpanAt; intros; omega)

theorem Args.spillGrid (a : Args s) (d : Changed m m' (SpanAt (frameAt s k) 8))
    (hk : k ≤ 80) (h : Grid m (gpr s 6) f) : Grid m' (gpr s 6) f := by
  have := a.localNat k hk
  have := a.depth
  have := a.above
  exact h.move d a.top (by unfold SpanAt; intros; omega)

theorem Saved.spill (h : Saved s m obj f) (a : Args s)
    (d : Changed m m' (SpanAt (frameAt s k) 8)) (hk : k = 48 ∨ k = 64) : Saved s m' obj f :=
  ⟨(a.spillKeep d (by omega) (by decide) (by omega)).trans h.object,
    (a.spillKeep d (by omega) (by decide) (by omega)).trans h.output,
    (a.spillKeep d (by omega) (by decide) (by omega)).trans h.last,
    a.spillGrid d (by omega) h.slots⟩

structure Outer (s t : X86.State σ) (pc obj i : Nat) (f : Index) : Prop
    extends Valid s t pc f.bits where
  locals : Saved s t.external obj f
  pos : dword t 15 = BitVec.ofNat 32 i

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem At.localWrite (p : At s t pc) (k : Nat) (le : k ≤ 80) :
    DataWritable t (gpr t 5 + (-BitVec.ofNat 64 k)) 8 := by
  rw [p.frame]; exact p.loaded.write (p.args.area k le)

omit [StackModel σ] in
theorem spillMember (p : Outer s t 0x4473 obj i f) (small : i ≤ 65536) :
    ∃ u, KeyScan s u 0x4493 i 0 ∧ Current s u.external obj i f := by
  obtain ⟨a,wa⟩ := x4473 p.site (p.localWrite 48 (by decide))
  rw [p.frame 48] at wa
  obtain ⟨pa,da,old⟩ := p.toAt.store wa (by decide) (by decide)
  obtain ⟨b,hb,gb⟩ := x4477 pa.site.start
  have pos : dword a 15 = BitVec.ofNat 32 i := by rw [dword,wa.regs]; exact p.pos
  rw [pos,u32_widen (by omega)] at gb
  obtain ⟨c,hc,gc⟩ := x447a hb
  have idx : gpr b 0 = BitVec.ofNat 64 i := by rw [gb]; rfl
  rw [idx,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  have pc := pa.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  obtain ⟨d,wd⟩ := x447e pc.site (pc.localWrite 64 (by decide))
  rw [pc.frame 64] at wd
  obtain ⟨pd,dd,offset⟩ := pc.store wd (by decide) (by decide)
  rw [hc.mem] at dd
  have state : Current s d.external obj i f := by
    refine ⟨(p.locals.spill p.args da (by decide)).spill p.args dd (by decide),?_,?_⟩
    · rw [p.args.spillKeep dd (by decide) (by decide) (by decide),old]; exact p.current
    · rw [offset,gc]; rfl
  obtain ⟨e,he,ge⟩ := x4482 pd.site.start
  have addr : gpr d 6 + (gpr d 0 <<< (2 : Nat)) + 0 = cell i 0 := by
    have base : gpr d 6 = values := by rw [wd.regs,gc,gb,wa.regs]; exact p.tableBase
    rw [base,wd.regs,gc]; rfl
  rw [addr] at ge
  obtain ⟨r,hr,gr⟩ := x4486 he
  have loc : gpr e 12 + 8 = cell i 8 := by
    have z : gpr e 12 = cell i 0 := by rw [ge]; rfl
    rw [z,cell,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]; rfl
  rw [loc] at gr
  obtain ⟨g,hg,gg⟩ := x448a hr
  obtain ⟨u,hu,gu⟩ := x4491 hg
  rw [BitVec.xor_self] at gu
  have pu := pd.later hu (by rw [gu,gg,gr,ge]; rfl) (by rw [gu,gg,gr,ge]; rfl)
  refine ⟨u,⟨pu,?_,?_,?_,?_,?_⟩,hu.mem.symm ▸ state⟩
  · rw [dword,gu,gg,gr,ge,wd.regs,gc,gb]; exact pos
  · rw [gu,gg,gr,ge,wd.regs,gc,gb,wa.regs]; exact p.strings
  · rw [gu,gg,gr]; rfl
  · rw [gu]; rfl
  · rw [gu,gg]; rfl

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
