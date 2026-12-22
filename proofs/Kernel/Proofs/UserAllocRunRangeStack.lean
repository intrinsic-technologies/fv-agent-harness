import Kernel.Proofs.UserAllocRunLeaf
import Kernel.Proofs.UserMapRunFlush

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees SlotMap
open Kernel.Proofs.Direct.UserMap (LayoutWords layoutArea leaves count_nat current cr3Addr cr3_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Room (st : Addr) : Prop where
  lo : 0x1220000 ≤ st.toNat
  hi : st.toNat + 24 ≤ 0x1240000

def scratchFree (st p : Addr) := ¬ Window st.toNat 16 p
def rangeFree (s : Fin 16) (st p : Addr) := scratchFree st p ∧ outside s p
def saved2M (st : Addr) (x : View) := memStore x.ram (st+8#64) x.regs[5]
def saved4K (st : Addr) (x : View) := memStore (saved2M st x) st x.regs[3]

structure RangeMem (s : Fin 16) (st : Addr) (m n : Ram) : Prop where
  frame : Frame (rangeFree s st) m n
  image : UserState.Image m → UserState.Image n

variable {s : Fin 16} {st : Addr} {m n r : Ram} {x : View}

theorem Room.stack (h : Room st) : Inside Workspace st 24 := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Room.read (h : Room st) : Inside Inputs st 24 :=
  h.stack.mono fun _ => Workspace.input

theorem Room.saved (h : Room st) (s : Fin 16) : Inside (outside s) st 24 := by
  have cnt := count_nat s
  have tbl := (BootPT.slot_bounds s).1
  have base := (table_geometry s (p := 3) (by decide)).1
  obtain ⟨lo,hi⟩ := h
  refine ⟨by omega,by omega,?_⟩
  intro p l u
  unfold outside leaves Window
  omega

theorem Room.retArea (h : Room st) (s : Fin 16) :
    Inside (rangeFree s st) (st+16#64) 8 := by
  have saved := h.saved s
  have lo := h.lo
  have hi := h.hi
  apply Inside.plus (k := 16) (by omega) (by omega)
  exact fun p l u => ⟨by unfold scratchFree Window; omega,saved.2.2 p (by omega) (by omega)⟩

theorem Room.curArea (h : Room st) (s : Fin 16) : Inside (rangeFree s st) 0x20d1f0 4 := by
  have lo := h.lo
  have tbl := (BootPT.slot_bounds s).1
  have base := (table_geometry s (p := 3) (by decide)).1
  have cnt := count_nat s
  refine ⟨by decide,by decide,?_⟩
  intro p l u
  simp only [BitVec.reduceToNat] at l u
  unfold rangeFree scratchFree outside leaves Window
  omega

theorem Room.rootArea (h : Room st) (s : Fin 16) : Inside (rangeFree s st) (cr3Addr s) 8 := by
  have lo := h.lo
  have tbl := (BootPT.slot_bounds s).1
  have base := (table_geometry s (p := 3) (by decide)).1
  have cnt := count_nat s
  have root := cr3_nat s
  refine ⟨by omega,by omega,?_⟩
  intro p l u
  unfold rangeFree scratchFree outside leaves Window
  omega

theorem Room.sp (st : Addr) : st+16#64-8#64 = st+8#64 := by
  rw [show (16#64) = 8#64 + 8#64 from rfl,← BitVec.add_assoc,BitVec.add_sub_cancel]

theorem Room.addr (h : Room st) : (st+8#64).toNat = st.toNat + 8 :=
  addr_sum st 8 (by have := h.hi; omega)

theorem Room.save2M (h : Room st) (x : View) : Frame (scratchFree st) x.ram (saved2M st x) := by
  have a := h.addr
  have hi := h.hi
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p sep l u
  exact sep ⟨by omega,by omega⟩

theorem Room.save4K (h : Room st) (x : View) : Frame (scratchFree st) x.ram (saved4K st x) :=
  Frame.afterWrite _ _ _ (h.save2M x) (by have := h.hi; omega) fun p sep l u => sep ⟨l,by omega⟩

theorem Room.layout (h : Room st) (f : Frame (scratchFree st) m n)
    (words : LayoutWords m) : LayoutWords n := by
  have lo := h.lo
  apply words.frame
  apply f.mono
  intro p hp
  unfold layoutArea Window at hp
  unfold scratchFree Window
  omega

theorem Room.effect (h : Room st) (save : Frame (scratchFree st) m n)
    (frame : Frame (outside s) n r) (image : UserState.Image n → UserState.Image r) :
    RangeMem s st m r := by
  refine ⟨(save.mono fun _ q => q.1).trans (frame.mono fun _ q => q.2),?_⟩
  intro img
  apply image
  apply img.frame
  apply save.mono
  intro p hp
  obtain ⟨lo,hi⟩ := h
  unfold UserState.Protected BootPT.area Descriptors.Area at hp
  unfold scratchFree Window
  omega

theorem RangeMem.cur (a : RangeMem s st m n) (h : Room st) : current n s = current m s := by
  unfold current
  rw [a.frame.load (n := 32) (h.curArea s)]

theorem RangeMem.root (a : RangeMem s st m n) (h : Room st) :
    memLoad n (cr3Addr s) 64 = memLoad m (cr3Addr s) 64 := a.frame.load (h.rootArea s)

theorem RangeMem.fetch (a : RangeMem s st m n) (h : Room st) :
    memLoad n (st+16#64) 64 = memLoad m (st+16#64) 64 := a.frame.load (h.retArea s)

end Kernel.Proofs.Direct.SlotModel.UserAlloc
