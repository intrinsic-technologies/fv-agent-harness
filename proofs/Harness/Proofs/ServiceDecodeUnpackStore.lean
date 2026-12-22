import Harness.Proofs.ServiceDecodeUnpackGrid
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

theorem Args.slotArea (a : Args s) (hk : k < 20) : Area (slot (gpr s 6) k) 4 := by
  have := slot_nat a.top hk
  have := a.above
  have := a.top
  have := a.depth
  exact .inr (.inl (by omega))

theorem Args.keepLocal (a : Args s) (d : Changed m m' (SpanAt (slot (gpr s 6) k) 4))
    (hk : k < 20) (le : n ≤ 80) :
    memLoad m' (frameAt s n) 64 = memLoad m (frameAt s n) 64 := by
  have := slot_nat a.top hk
  have := a.above
  have := a.top
  have := a.depth
  have := a.localNat n le
  exact d.load _ _ (by omega) (by unfold SpanAt; intros; omega)

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem assign (p : At s t 0x4543) (hk : k < 20)
    (w : PutBlock t u 0x4548 (slot (gpr s 6) k) (BitVec.ofNat 32 i))
    (h : Current s t.external obj i f) :
    At s u 0x4548 ∧ Saved s u.external obj (put f k i) ∧
      memLoad u.external (frameAt s 64) 64 = rowIndex i ∧
      (memLoad u.external (frameAt s 48) 64).setWidth 32 = f.bits := by
  have := slot_nat p.args.top hk
  have := p.args.top
  have := p.args.above
  have := p.args.depth
  have write : SlotWrite t.external u.external (slot (gpr s 6) k) i := by
    rw [w.mem]
    exact ⟨change _ _ _ (by omega),p.loaded.self (s := t) _ _ (p.args.slotArea hk) (by decide) (by decide)⟩
  refine ⟨⟨p.args,w.ready,w.rip,p.wide,p.path.join (walk_one w.next),
    p.delta.trans (write.change.widen (by intro l hl; right; unfold SpanAt at *; omega)),
    by rw [w.regs]; exact p.bp,by change gpr u 4 = _; rw [w.regs]; exact p.sp⟩,
    ⟨(p.args.keepLocal write.change hk (by decide)).trans h.object,
      (p.args.keepLocal write.change hk (by decide)).trans h.output,
      (p.args.keepLocal write.change hk (by decide)).trans h.last,
      h.slots.update write p.args.top hk⟩,
    (p.args.keepLocal write.change hk (by decide)).trans h.offset,?_⟩
  rw [p.args.keepLocal write.change hk (by decide),h.bits]

structure Advanced (s t : X86.State σ) (obj i : Nat) (f : Index) : Prop
    extends Valid s t 0x45b9 f.bits where
  locals : Saved s t.external obj f
  row : memLoad t.external (frameAt s 64) 64 = rowIndex i

theorem recordKey (p : KeyScan s t 0x453f i k) (hk : k < 20)
    (h : Current s t.external obj i f) (base : gpr t 6 = values) :
    ∃ u, Advanced s u obj i (put f k i) := by
  obtain ⟨a,ha,ga⟩ := x453f p.site.start (p.localRead 72 (by decide))
  rw [p.frame 72,h.output] at ga
  have pa := p.toAt.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  have loc : gpr a 13 + (gpr a 3 <<< (2 : Nat)) + 0 = slot (gpr s 6) k := by
    have idx : gpr a 3 = BitVec.ofNat 64 k := by rw [ga]; exact p.index
    rw [idx,ga]; rfl
  obtain ⟨b,w⟩ := x4543 pa.site (pa.loaded.write (loc.symm ▸ p.args.slotArea hk))
  have val : dword a 15 = BitVec.ofNat 32 i := by rw [dword,ga]; exact p.row
  rw [loc,val] at w
  obtain ⟨pb,state,offset,old⟩ := assign pa hk w (obj := obj) (f := f) (by rw [ha.mem]; exact h)
  obtain ⟨c,hc,gc⟩ := x4548 pb.site.start (pb.localRead 48 (by decide))
  rw [pb.frame 48] at gc
  obtain ⟨d,hd,gd⟩ := x454c hc
  have maskEq : dword c 12 = f.bits := by rw [dword,gc]; exact old
  have idx : dword c 3 = BitVec.ofNat 32 k := by
    have pos : gpr c 3 = BitVec.ofNat 64 k := by rw [gc,w.regs,ga]; exact p.index
    rw [dword,pos,u32_narrow]
  rw [maskEq,idx,bitOffset,u32_nat (by omega),Nat.mod_eq_of_lt (by omega)] at gd
  obtain ⟨e,he,ge⟩ := x4550 hd
  have pe := pb.later he (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
  refine ⟨e,⟨⟨pe,?_,?_,?_⟩,he.mem.symm ▸ state,he.mem.symm ▸ offset⟩⟩
  · rw [ge,gd,gc,w.regs,ga]; exact p.strings
  · rw [ge,gd,gc,w.regs,ga]; exact base
  · rw [dword,ge,gd]; exact low32 _

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
