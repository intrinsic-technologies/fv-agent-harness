import Kernel.Proofs.UserImageRunPreflight
import Kernel.Proofs.UserMapRunLayout

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

structure Entry (s d : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x20bb40
  sp : x.regs[4] = 0x123feb8
  dst : x.regs[7].setWidth 32 = BitVec.ofNat 32 d.val
  src : x.regs[6].setWidth 32 = BitVec.ofNat 32 s.val
  layout : UserMap.LayoutWords x.ram
  tree : UserState.Tree x.ram s

structure Ready (s d : Fin 16) (x y : View) : Prop where
  index : y.regs[0] = bump d.val
  sp : y.regs[4] = 0x123fe60
  bp : y.regs[5] = 0x123feb0
  ptr : y.regs[6] = table s 35
  high : y.regs[7] = 0xffff800000003000
  root : y.regs[12] = c6iMetalLayout.slotPml4 s
  src : y.regs[14] = bump (hugePages s)
  keep : KeepsRegs [0,1,2,4,5,6,7,12,14] x.regs y.regs
  mem : y.ram = stored x

structure Scanned (s d : Fin 16) (x y : View) : Prop extends Ready s d x y where
  result : (y.pc = 0x20bc02 ∧ Fits (stored x) s d) ∨
    (y.pc = 0x20bd81 ∧ ∃ i, hugePages d ≤ i ∧ i < hugePages s ∧ PresentLarge (stored x) s i)

variable {x y : View} {s d : Fin 16}

theorem Capacity.stored_eq (c : Capacity d x y) : stored y = stored x := by
  unfold stored
  rw [c.mem,c.keep 5 (by decide) (by decide),c.keep 15 (by decide) (by decide),
    c.keep 14 (by decide) (by decide),c.keep 13 (by decide) (by decide),
    c.keep 12 (by decide) (by decide),c.keep 3 (by decide) (by decide)]

theorem stored_layout (h : UserMap.LayoutWords x.ram) : UserMap.LayoutWords (stored x) := by
  apply h.frame ((stored_frame x).mono ?_)
  intro p hp
  unfold UserMap.layoutArea Window at hp
  unfold Window
  omega

theorem stored_tree (h : UserState.Tree x.ram s) : UserState.Tree (stored x) s := by
  apply h.frame ((stored_frame x).mono ?_)
  intro p hp
  have harea := UserState.pages_area s p hp
  unfold BootPT.area at harea
  unfold Window
  omega

theorem enter (h : Entry s d x) : Cert 33 x (fun y =>
    y.pc = 0x20bbe4 ∧ y.regs[1] = bump (hugePages d) ∧ Ready s d x y) := by
  have layout := stored_layout (x := x) h.layout
  refine (capacity h.pc h.dst (h.layout.size d)).bind (m := 24) fun a c => ?_
  have sp := (c.keep 4 (by decide) (by decide)).trans h.sp
  refine (save c.pc sp).bind (m := 16) fun b t => ?_
  have bm := t.mem.trans c.stored_eq
  have arg : b.regs[6].setWidth 32 = BitVec.ofNat 32 s.val := by
    rw [t.regs 6 (by decide) (by decide), c.keep 6 (by decide) (by decide),h.src]
  refine (source_limit t.pc arg (bm.symm ▸ layout.size s)).bind (m := 7) fun z l => ?_
  have zm := l.mem.trans bm
  refine (locate l.pc l.index (zm.symm ▸ layout.slot s)).weaken fun y loc => ?_
  refine ⟨loc.pc,?_,?_,?_,?_,loc.src,loc.high,loc.root,?_,?_,loc.mem.trans zm⟩
  · rw [loc.keep 1 (by decide) (by decide),l.keep 1 (by decide) (by decide),
      t.regs 1 (by decide) (by decide),c.limit]
  · rw [loc.keep 0 (by decide) (by decide),l.keep 0 (by decide) (by decide),
      t.regs 0 (by decide) (by decide),c.index]
  · rw [loc.keep 4 (by decide) (by decide),l.keep 4 (by decide) (by decide),t.sp]
  · rw [loc.keep 5 (by decide) (by decide),l.keep 5 (by decide) (by decide),t.bp]
  · rw [loc.keep 14 (by decide) (by decide),l.limit]
  · refine KeepsRegs.trans (c.keep.mono ?_) <|
      KeepsRegs.trans (t.regs.mono ?_) <| KeepsRegs.trans (l.keep.mono ?_) (loc.keep.mono ?_)
    all_goals simp

theorem scan (h : Entry s d x) : ∃ n, Cert n x (Scanned s d x) := by
  obtain ⟨n,run⟩ := preflight (stored_tree (x := x) h.tree) d
  refine ⟨33+n,(enter h).bind ?_⟩
  rintro y ⟨pc,idx,r⟩
  refine (run y r.mem pc idx r.ptr r.src).weaken fun z q => ?_
  have result := q.result
  rw [r.mem] at result
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,r.keep.trans (q.regs.mono ?_),q.mem.trans r.mem⟩,result⟩
  · exact (q.regs 0 (by decide) (by decide)).trans r.index
  · exact (q.regs 4 (by decide) (by decide)).trans r.sp
  · exact (q.regs 5 (by decide) (by decide)).trans r.bp
  · exact (q.regs 6 (by decide) (by decide)).trans r.ptr
  · exact (q.regs 7 (by decide) (by decide)).trans r.high
  · exact (q.regs 12 (by decide) (by decide)).trans r.root
  · exact (q.regs 14 (by decide) (by decide)).trans r.src
  · simp

end Kernel.Proofs.Direct.UserImage
