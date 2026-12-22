import Kernel.Proofs.PrepPciCycleRun
import Kernel.Proofs.PrepPciEdges
import Kernel.Proofs.PrepPciProbe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {g : Setup} {a : UInt32} {bars : List UInt32} {pc : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem Fall.sp (out : Fall pc x y) : y.sp = x.sp := by
  change y.regs[4] = x.regs[4]
  rw [out.regs]

theorem ReadCode.bar0 (code : ReadCode pc 0x80300010) (ip : x.pc = pc)
    (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x {latch := a,bars} (fun y p =>
      IOResult x (pc+25) (bars.getD 0 0) y ∧ p = barState 0 bars) := by
  refine Block.weaken (code.run (g := g) (p := {latch := a,bars}) ip sp back) ?_
  rintro y p ⟨io,rfl⟩
  rw [← bar_read (h := g.h) (i := 0) (by decide)]
  exact ⟨io,rfl⟩

theorem original_run (ip : x.pc = 0x20b3f4) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x (query a) (Wrote 0x20b483 AtProbe x.ram g.h.barMasks) := by
  refine Block.bind (read_20b3f4.bar0 (g := g) (a := a) (bars := resetBars) ip sp back) ?_
  rintro y p ⟨rd,rfl⟩
  refine Block.cert (original_zero rd.ip rd.eax) ?_
  intro z zero
  have stack := zero.sp.trans rd.sp
  have kept : Kept 0x123fec0 x.ram z.ram := by rw [zero.ram]; exact rd.kept
  refine Block.bind (Cycle.original.run (g := g) (a := barAddr 0) (bars := resetBars)
    zero.ip stack kept.back) ?_
  intro t q checked
  obtain ⟨latch,rfl⟩ := checked.pci
  have idx : t.regs[14] = 5 := Cycle.Checked.full (r := .original) checked
  refine Block.cert (original_end checked.pc idx (checked.held.sp.trans stack)) ?_
  rintro u ⟨next,st,mem⟩
  have frame : Kept 0x123fec0 x.ram u.ram := by rw [mem]; exact kept.trans checked.kept
  refine Block.weaken (probe_run (g := g) (a := latch) next st frame.back) ?_
  intro v r post
  exact ⟨post.ip,post.sp,post.final,frame.trans post.kept,post.pci⟩

theorem mapped_run (ip : x.pc = 0x20b5bc) (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (ok : g.h.Supported) :
    Block g x {latch := a,bars := placed} (Configured g x.ram) := by
  refine Block.bind (read_20b5bc.bar0 (g := g) (a := a) (bars := placed) ip sp back) ?_
  rintro y p ⟨rd,rfl⟩
  refine Block.cert (mapped_zero rd.ip rd.eax) ?_
  intro z zero
  have stack := zero.sp.trans rd.sp
  have kept : Kept 0x123fec0 x.ram z.ram := by rw [zero.ram]; exact rd.kept
  refine Block.bind (Cycle.mapped.run (g := g) (a := barAddr 0) (bars := placed)
    zero.ip stack kept.back) ?_
  intro t q checked
  obtain ⟨latch,rfl⟩ := checked.pci
  have idx : t.regs[14] = 5 := Cycle.Checked.full (r := .mapped) checked
  refine Block.cert (mapped_end checked.pc idx) ?_
  intro u post
  have frame : Kept 0x123fec0 x.ram u.ram := by rw [post.ram]; exact kept.trans checked.kept
  exact Block.weaken (enable_run (a := latch) post.ip
    (post.sp.trans (checked.held.sp.trans stack)) frame.back ok) fun out => out.prepend frame

structure Restored (x y : View) (p : Pci) : Prop where
  pc : y.pc = 0x20b577
  sp : y.sp = 0x123fec0
  bx : y.regs[3] = 0
  status : y.regs[15] = x.regs[15]
  idx : y.regs[12] = 5
  kept : Kept 0x123fec0 x.ram y.ram
  pci : ∃ latch, p = query latch

theorem restored_run (ip : x.pc = 0x20b518) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x (query a) (Restored x) := by
  refine Block.bind (read_20b518.bar0 (g := g) (a := a) (bars := resetBars) ip sp back) ?_
  rintro y p ⟨rd,rfl⟩
  refine Block.cert (restored_zero rd.ip rd.eax rd.sp) ?_
  rintro z ⟨pc,stack,bx,status,mem⟩
  have kept : Kept 0x123fec0 x.ram z.ram := by rw [mem]; exact rd.kept
  refine Block.weaken (Cycle.restored.run (g := g) (a := barAddr 0) (bars := resetBars)
    pc stack kept.back) ?_
  intro t q checked
  exact ⟨checked.pc,checked.held.sp.trans stack,(checked.held.bx rfl).trans bx,
    checked.held.status.trans (status.trans (rd.keep 15 (by decide) (by decide))),
    Cycle.Checked.full (r := .restored) checked,kept.trans checked.kept,checked.pci⟩

structure Measured (g : Setup) (m : Ram) (y : View) (p : Pci) : Prop where
  sp : y.sp = 0x123fec0
  kept : Kept 0x123fec0 m y.ram
  pci : ∃ a, p = {latch := a, bars := g.h.barMasks}
  out : (y.pc = 0x20b4da ∧ ∃ i, i ≤ 5 ∧ y.regs[14] = bump i ∧ (i = 5 ↔ SizeCheck g.h)) ∨
    (y.pc = 0x20b4e4 ∧ ¬ SizeCheck g.h)

omit [Kernel.Proofs.NetworkConfig] in
theorem mask_rest (zero : Sized g.h 1) :
    Cycle.sizing.Matched g.h.barMasks 5 ↔ SizeCheck g.h := by
  constructor
  · intro rest j hi
    by_cases first : j = 0
    · exact zero _ (by omega)
    rw [bar_read hi]
    exact rest j (by omega) (by omega)
  · intro all j lo hi
    have eq := all j (by omega)
    rw [bar_read (by omega)] at eq
    exact eq

theorem measure_run (ip : x.pc = 0x20b483) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x {latch := a,bars := g.h.barMasks} (Measured g x.ram) := by
  refine Block.bind (read_20b483.run (g := g) (p := {latch := a,bars := g.h.barMasks}) ip sp back) ?_
  rintro y p ⟨rd,rfl⟩
  refine Block.cert (mask_zero (g := g) rd.ip rd.eax) ?_
  rintro z ⟨regs,mem,out⟩
  have stack : z.sp = 0x123fec0 := by
    change z.regs[4] = _
    rw [regs]; exact rd.sp
  have kept : Kept 0x123fec0 x.ram z.ram := by rw [mem]; exact rd.kept
  rcases out with ⟨pc,zero⟩ | ⟨fail,miss⟩
  · refine Block.weaken (Cycle.sizing.run (g := g) (a := barAddr 0) (bars := g.h.barMasks)
      pc stack kept.back) ?_
    intro t q checked
    obtain ⟨i,hi,idx,result⟩ := checked.result
    exact ⟨checked.held.sp.trans stack,kept.trans checked.kept,checked.pci,
      .inl ⟨checked.pc,i,hi,idx,result.trans (mask_rest (g := g) zero)⟩⟩
  · exact Block.done ⟨stack,kept,⟨0x80300010,rfl⟩,.inr ⟨fail,fun ok => miss (fun j hj => ok j (by omega))⟩⟩

end Kernel.Proofs.Direct.PrepPci
