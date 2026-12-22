import Kernel.Proofs.UserCopyRunAlign
import Kernel.Proofs.UserCopyRunHuge

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Request (m : Ram) (wr : Bool) (i : Fin 16) (va stop s ret : Addr) (x : View) : Prop
    extends Caller s ret x where
  index : x.regs[7] = bump i.val
  start : x.regs[6] = va
  last : x.regs[2] = stop
  write : mode x = wr
  data : UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat+16 ≤ 0x123fff8

variable {m : Ram} {huge wr : Bool} {i : Fin 16} {va stop s ret : Addr} {x y : View}

theorem Request.saved (h : Request m wr i va stop s ret x) :
    Frame (SlotInit.pages i) m (savedBP s x) := by
  refine h.frame.trans (h.toCaller.frame.mono ?_)
  intro p hp
  have lo := (BootPT.slot_bounds i).1
  have hi := h.hi
  unfold SlotInit.pages Window at hp
  unfold Window
  omega

theorem Request.layout (h : Request m wr i va stop s ret x) (a : Fixed s x y) :
    UserMap.LayoutWords y.ram := by
  rw [a.mem]
  refine h.data.frame (h.toCaller.frame.mono ?_)
  intro p hp
  have lo := h.lo
  unfold UserMap.layoutArea Window at hp
  unfold Window
  omega

theorem Request.bounds (h : Request m wr i va stop s ret x)
    (b : Bounds huge (page huge va) stop) : Bounds huge (page huge x.regs[6]) x.regs[2] := by
  rw [h.start,h.last]
  exact b

open Classical in
noncomputable def pageResult (huge wr : Bool) (m : Ram) (i : Fin 16) (va stop : Addr) : Addr :=
  if Permitted huge wr m i (page huge va) stop then 0 else fault

theorem check_table (m : Ram) (huge wr : Bool) (i : Fin 16)
    (b : Bounds huge (page huge va) stop) :
    ∃ n, ∀ {s ret x}, Request m wr i va stop s ret x →
      ∀ y, Table huge i s x y → y.pc = modePC huge → y.regs[1] = x.regs[1] →
        Cert n y (Access.Post s ret (pageResult huge wr m i va stop) x) := by
  obtain ⟨n,run⟩ := scan_frame m huge wr i b _ (Nat.le_refl _)
  refine ⟨2 + (3 + (maskCost huge + n)),?_⟩
  intro s ret x h y table pc rcx
  refine (prepare pc table rcx).bind ?_
  intro z p
  refine (align p.2.1 p.1 p.2.2 (h.bounds b)).bind ?_
  intro u a
  refine a.cursor.bind ?_
  intro v r
  rw [h.write,h.start,h.last] at r
  exact run h.toCaller h.saved v r

noncomputable def largeResult (m : Ram) (wr : Bool) (i : Fin 16) (va stop : Addr) : Addr :=
  if va.toNat < origin true then fault else
    if (cap i).toNat < stop.toNat then fault else pageResult true wr m i va stop

theorem reject (call : Caller s ret x) (a : Rejected s x y) (pc : y.pc = 0x207e84) :
    Cert 2 y (Access.Post s ret fault x) := by
  have eq : y.regs[0] = fault := a.ax
  rw [← eq]
  exact finish .unchanged call pc a.toFixed

theorem check_upper (m : Ram) (wr : Bool) (i : Fin 16)
    (lt : va.toNat < stop.toNat) (lo : ¬ va.toNat < origin true) :
    ∃ n, ∀ {s ret x}, Request m wr i va stop s ret x →
      ∀ y, Rejected s x y → y.pc = 0x207df7 → y.regs[9] = cap i →
        Cert n y (Access.Post s ret (largeResult m wr i va stop) x) := by
  unfold largeResult
  rw [ite_eq_right lo]
  by_cases hi : (cap i).toNat < stop.toNat
  · rw [ite_eq_left hi]
    refine ⟨2 + 2,?_⟩
    intro s ret x h y a pc bound
    refine (upper pc a bound).bind ?_
    intro z p
    exact reject h.toCaller p.1 (p.2.trans (ite_eq_left (by rw [h.last]; exact hi)))
  rw [ite_eq_right hi]
  have b := page_bounds (Nat.le_of_not_lt lo) lt
    (Nat.le_trans (Nat.le_of_not_lt hi) (cap_limit i))
  obtain ⟨n,run⟩ := check_table m true wr i b
  refine ⟨2 + (8 + n),?_⟩
  intro s ret x h y a pc bound
  refine (upper pc a bound).bind ?_
  intro z p
  have next := p.2.trans (ite_eq_right (by rw [h.last]; exact hi))
  refine (large_table next p.1 h.index (h.layout p.1.toFixed)).bind ?_
  intro v t
  exact run h v t.1 t.2.1 t.2.2

theorem check_large (m : Ram) (wr : Bool) (i : Fin 16)
    (lt : va.toNat < stop.toNat) :
    ∃ n, ∀ {s ret x}, Request m wr i va stop s ret x →
      ∀ y, Selected s x y → y.pc = 0x207da9 →
        Cert n y (Access.Post s ret (largeResult m wr i va stop) x) := by
  by_cases lo : va.toNat < origin true
  · unfold largeResult
    rw [ite_eq_left lo]
    refine ⟨12 + (3 + 2),?_⟩
    intro s ret x h y a pc
    refine (capacity pc a h.index (h.layout a.toFixed)).bind ?_
    intro z p
    refine (lower p).bind ?_
    intro u q
    exact reject h.toCaller q.1 (q.2.2.trans (ite_eq_left (by rw [h.start]; exact lo)))
  obtain ⟨n,run⟩ := check_upper m wr i lt lo
  refine ⟨12 + (3 + n),?_⟩
  intro s ret x h y a pc
  refine (capacity pc a h.index (h.layout a.toFixed)).bind ?_
  intro z p
  refine (lower p).bind ?_
  intro u q
  exact run h u q.1 (q.2.2.trans (ite_eq_right (by rw [h.start]; exact lo))) q.2.1

end Kernel.Proofs.Direct.UserCopy.Leaf
