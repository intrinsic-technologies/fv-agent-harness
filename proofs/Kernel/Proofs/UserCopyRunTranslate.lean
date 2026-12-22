import Kernel.Proofs.UserCopyRunChecked
import Kernel.Proofs.UserCopyRunLoopSites
import Kernel.Proofs.UserCopyRunLookup
import Kernel.Proofs.UserMapRunVa

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def vaOf (wr : Bool) (dst src : Addr) := if wr then dst else src
def translatedPC (wr : Bool) : Addr := if wr then 0x205c35 else 0x205a05
def offCall (s p : Addr) := ¬ Window (s-16).toNat 16 p

structure Lookup (wr : Bool) (i : Fin 16) (s dst src : Addr) (x y : View) : Prop extends
    UserMap.TranslateCaller i (vaOf wr dst src) (s-8#64) (translatedPC wr) y where
  mem : y.ram = memStore x.ram (s-8#64) (translatedPC wr)
  kept : KeepsRegs [4,6,7] x.regs y.regs

variable {m : Ram} {wr : Bool} {i : Fin 16} {s ret dst src len p : Addr} {x y z : View}

theorem slot_input (data : CallData i s m) (hi : s.toNat + 80 ≤ 0x123fff8) :
    Inside Inputs (s+12) 4 := by
  have := data.lo
  have o : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  exact ⟨by omega,by omega,fun a l u => .inl (by unfold Workspace; omega)⟩

theorem lookup (pc : x.pc = lookupPC wr) (a : Cursors s dst src len x)
    (slot : memLoad x.ram (s+12) 32 = BitVec.ofNat 32 i.val)
    (data : CallData i s x.ram) (hi : s.toNat + 80 ≤ 0x123fff8) :
    Cert 3 x (Lookup wr i s dst src x) := by
  have stack := data.area
  have input := slot_input data hi
  have ix : x.regs[5]+0xffffffffffffffcc#64 = s+12 := by rw [a.bp]; simp [BitVec.add_assoc]
  apply Cert.atPc pc
  cases wr
  case' false => bulk_from_lookup [ix,a.sp]
  case' true => bulk_to_lookup [ix,a.sp]
  all_goals
    apply Cert.done
    refine ⟨data.invoke rfl ?_ ?_ ?_ ?_ (by decide),?_,?_⟩
    · simp [a.srcReg,a.dstReg,vaOf]
    · simpa [ix] using slot
    · simp [a.sp]
    · simp [a.sp,translatedPC]
    · simp [a.sp,translatedPC]
    intro j hj keep
    simp at keep
    simp (disch := omega)

structure Translated (wr : Bool) (s dst src len pa : Addr) (x y : View) : Prop extends
    Cursors s dst src len y where
  pc : y.pc = translatedPC wr
  result : y.regs[0] = pa
  frame : Frame (offCall s) x.ram y.ram

theorem Lookup.unchanged (a : Lookup wr i s dst src x y) (data : CallData i s x.ram)
    (f : Frame (SlotInit.pages i) m x.ram) : Frame (SlotInit.pages i) m y.ram := by
  rw [a.mem]
  refine f.trans ((data.frame _).mono ?_)
  intro q h
  have := (BootPT.slot_bounds i).1
  have := data.hi
  have := data.sub
  unfold SlotInit.pages Window at h
  unfold Window
  omega

theorem Lookup.resume (a : Lookup wr i s dst src x y) (data : CallData i s x.ram)
    (f : Frame (SlotInit.pages i) m x.ram) (c : Cursors s dst src len x)
    (t : UserMap.Translated i (vaOf wr dst src) (s-8#64) (translatedPC wr) y z) :
    Translated wr s dst src len (UserMap.translatePA m i (vaOf wr dst src)) x z := by
  have regs := (a.kept.mono (d := [0,1,2,4,6,7,8,9]) (by simp <;> grind)).trans t.regs
  refine ⟨⟨t.sp.trans (BitVec.sub_add_cancel _ _),
    (regs 5 (by decide) (by decide)).trans c.bp,
    (regs 3 (by decide) (by decide)).trans c.bx,
    (regs 14 (by decide) (by decide)).trans c.srcReg,
    (regs 15 (by decide) (by decide)).trans c.dstReg⟩,t.pc,
    t.result.trans (UserMap.translate_frame _ (a.unchanged data f)).1,?_⟩
  have lo := data.lo
  have sub := data.sub
  have top : (s-16).toNat+16 = s.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  have eq : s-8#64-8#64 = s-16 := by bv_kernel
  have first : Frame (offCall s) x.ram y.ram := by
    rw [a.mem]
    refine (data.frame _).mono ?_
    intro q h
    unfold offCall Window at h
    unfold Window
    omega
  refine first.trans (t.frame.mono ?_)
  intro q h
  unfold UserMap.offStack
  rw [eq]
  unfold offCall Window at h
  unfold Window
  omega

theorem translate (pc : x.pc = lookupPC wr) (c : Cursors s dst src len x)
    (slot : memLoad x.ram (s+12) 32 = BitVec.ofNat 32 i.val)
    (data : CallData i s x.ram) (hi : s.toNat + 80 ≤ 0x123fff8)
    (f : Frame (SlotInit.pages i) m x.ram) :
    Cert (3 + UserMap.translateCost m i (vaOf wr dst src)) x
      (Translated wr s dst src len (UserMap.translatePA m i (vaOf wr dst src)) x) := by
  refine (lookup pc c slot data hi).bind ?_
  intro y a
  have run := UserMap.translate_leaf a.toTranslateCaller
  rw [(UserMap.translate_frame _ (a.unchanged data f)).2] at run
  exact run.weaken fun _ t => a.resume data f c t

end Kernel.Proofs.Direct.UserCopy.Bulk
