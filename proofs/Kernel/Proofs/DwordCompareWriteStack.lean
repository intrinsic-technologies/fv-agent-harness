import Kernel.Proofs.DwordCompareWriteSites
import Kernel.Proofs.DwordCompareTxStack

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {a ret : Addr} {x : View} {r : Regs} {m n : Ram}

def stack (x : View) (a : Addr) : Ram :=
  memStore (memStore (memStore x.ram (a+16) x.regs[5]) (a+8) x.regs[14]) a x.regs[3]

structure Saved (r : Regs) (a ret : Addr) (m : Ram) : Prop where
  bx : memLoad m a 64 = r[3]
  r14 : memLoad m (a+8) 64 = r[14]
  bp : memLoad m (a+16) 64 = r[5]
  fetch : memLoad m (a+24) 64 = ret

theorem Saved.frame (h : Saved r a ret m) (area : Area a 32)
    (fr : Frame (Window a.toNat 32) m n) : Saved r a ret n := by
  have word (i : Nat) (hi : i+8 ≤ 32) :
      Inside (Window a.toNat 32) (a + BitVec.ofNat 64 i) 8 := by
    simpa using area.word 0 i (by omega) hi
  refine ⟨?_,(fr.load (n := 64) (word 8 (by decide))).trans h.r14,
    (fr.load (n := 64) (word 16 (by decide))).trans h.bp,
    (fr.load (n := 64) (word 24 (by decide))).trans h.fetch⟩
  exact (fr.load (n := 64) (a := a) (by simpa using word 0 (by decide))).trans h.bx

theorem saved (area : Area a 32) (fetch : memLoad x.ram (a+24) 64 = ret) :
    Saved x.regs a ret (stack x a) := by
  have hi := area.hi
  have e8 : (a+8#64).toNat = a.toNat+8 := addr_sum a 8 (by omega)
  have e16 : (a+16#64).toNat = a.toNat+16 := addr_sum a 16 (by omega)
  have e24 : (a+24#64).toNat = a.toNat+24 := addr_sum a 24 (by omega)
  constructor <;> direct_readback [stack]
  exact fetch

theorem stackFrame (x : View) (area : Area a 32) :
    Frame (fun p => ¬ Window a.toNat 24 p) x.ram (stack x a) := by
  have hi := area.hi
  have e8 : (a+8).toNat = a.toNat+8 := addr_sum a 8 (by omega)
  have e16 : (a+16).toNat = a.toNat+16 := addr_sum a 16 (by omega)
  unfold stack
  refine area.store _ (area.store _ (area.store _ (Frame.refl _) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
  all_goals omega

theorem stackPresent (x : View) (a : Addr) (p : Addr) (h : (peek x.ram p).isSome) :
    (peek (stack x a) p).isSome := by
  unfold stack
  exact memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ h))

structure Pushed (x : View) (a ret : Addr) (y : View) : Prop where
  pc : y.pc = 0x202727
  sp : y.regs[4] = a
  bp : y.regs[5] = a+16
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = stack x a
  saved : Saved x.regs a ret y.ram
  frame : Frame (fun p => ¬ Window a.toNat 24 p) x.ram y.ram

theorem enter (pc : x.pc = 0x202720) (sp : x.regs[4] = a+24) (area : Area a 32)
    (fetch : memLoad x.ram (a+24) 64 = ret) : Cert 4 x (Pushed x a ret) := by
  have s24 : a+24#64-8#64 = a+16#64 := by
    rw [show a+24#64 = a+16#64+8#64 from (BitVec.add_assoc a 16 8).symm,BitVec.add_sub_cancel]
  have s16 : a+16#64-8#64 = a+8#64 := by
    rw [show a+16#64 = a+8#64+8#64 from (BitVec.add_assoc a 8 8).symm,BitVec.add_sub_cancel]
  apply Cert.atPc pc
  slot_step ip202720 with [sp,s24]
  · exact area.inside.sub 16 8 (by decide)
  slot_step ip202721 with []
  slot_step ip202724 with [s16]
  · exact area.inside.sub 8 8 (by decide)
  slot_step ip202726 with [BitVec.add_sub_cancel]
  · simpa using area.inside.sub 0 8 (by decide)
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,saved area fetch,stackFrame x area⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

structure Restored (r : Regs) (top dest : Addr) (x y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = top
  bx : y.regs[3] = r[3]
  r14 : y.regs[14] = r[14]
  bp : y.regs[5] = r[5]
  value : y.regs[0] = x.regs[0]
  keep : KeepsRegs [3,4,5,14] x.regs y.regs
  ram : y.ram = x.ram

theorem exit (pc : x.pc = 0x2028b9) (sp : x.regs[4] = a) (area : Area a 32)
    (target : ret.toNat < 2^30) (h : Saved r a ret x.ram) :
    Cert 4 x (Restored r (a+32) ret x) := by
  have src := area.inside.mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip2028b9 with [sp]
  · simpa using src.sub 0 8 (by decide)
  slot_step ip2028ba with [BitVec.add_assoc]
  · exact src.sub 8 8 (by decide)
  slot_step ip2028bc with [BitVec.add_assoc]
  · exact src.sub 16 8 (by decide)
  refine Cert.retTo ip2028bd ret target rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact src.sub 24 8 (by decide)
  · exact h.fetch
  apply Cert.done
  refine ⟨rfl,by simp [BitVec.add_assoc],?_,?_,?_,by simp,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.r14
  · simpa using h.bp
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2]

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
