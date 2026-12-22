import Kernel.Proofs.DwordCompareTxStack

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {a ret : Addr} {x : View} {r : Regs} {m n : Ram}

def rxStack (x : View) (a : Addr) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore x.ram
    (a+64) x.regs[5]) (a+56) x.regs[15]) (a+48) x.regs[14])
    (a+40) x.regs[13]) (a+32) x.regs[12]) (a+24) x.regs[3]

structure RxSaved (r : Regs) (a ret : Addr) (m : Ram) : Prop where
  bx : memLoad m (a+24) 64 = r[3]
  r12 : memLoad m (a+32) 64 = r[12]
  r13 : memLoad m (a+40) 64 = r[13]
  r14 : memLoad m (a+48) 64 = r[14]
  r15 : memLoad m (a+56) 64 = r[15]
  bp : memLoad m (a+64) 64 = r[5]
  fetch : memLoad m (a+72) 64 = ret

theorem RxSaved.frame (h : RxSaved r a ret m) (area : Area a 80)
    (fr : Frame (Window (a.toNat+24) 56) m n) : RxSaved r a ret n :=
  ⟨(fr.load (n := 64) (area.word 24 24 (by decide) (by decide))).trans h.bx,
   (fr.load (n := 64) (area.word 24 32 (by decide) (by decide))).trans h.r12,
   (fr.load (n := 64) (area.word 24 40 (by decide) (by decide))).trans h.r13,
   (fr.load (n := 64) (area.word 24 48 (by decide) (by decide))).trans h.r14,
   (fr.load (n := 64) (area.word 24 56 (by decide) (by decide))).trans h.r15,
   (fr.load (n := 64) (area.word 24 64 (by decide) (by decide))).trans h.bp,
   (fr.load (n := 64) (area.word 24 72 (by decide) (by decide))).trans h.fetch⟩

theorem rxSaved (area : Area a 80) (fetch : memLoad x.ram (a+72) 64 = ret) :
    RxSaved x.regs a ret (rxStack x a) := by
  have hi := area.hi
  have e24 : (a+24#64).toNat = a.toNat+24 := addr_sum a 24 (by omega)
  have e32 : (a+32#64).toNat = a.toNat+32 := addr_sum a 32 (by omega)
  have e40 : (a+40#64).toNat = a.toNat+40 := addr_sum a 40 (by omega)
  have e48 : (a+48#64).toNat = a.toNat+48 := addr_sum a 48 (by omega)
  have e56 : (a+56#64).toNat = a.toNat+56 := addr_sum a 56 (by omega)
  have e64 : (a+64#64).toNat = a.toNat+64 := addr_sum a 64 (by omega)
  have e72 : (a+72#64).toNat = a.toNat+72 := addr_sum a 72 (by omega)
  constructor <;> direct_readback [rxStack]
  exact fetch

theorem rxFrame (x : View) (area : Area a 80) :
    Frame (fun p => ¬ Window a.toNat 72 p) x.ram (rxStack x a) := by
  have hi := area.hi
  have e24 : (a+24).toNat = a.toNat+24 := addr_sum a 24 (by omega)
  have e32 : (a+32).toNat = a.toNat+32 := addr_sum a 32 (by omega)
  have e40 : (a+40).toNat = a.toNat+40 := addr_sum a 40 (by omega)
  have e48 : (a+48).toNat = a.toNat+48 := addr_sum a 48 (by omega)
  have e56 : (a+56).toNat = a.toNat+56 := addr_sum a 56 (by omega)
  have e64 : (a+64).toNat = a.toNat+64 := addr_sum a 64 (by omega)
  unfold rxStack
  refine area.store _ (area.store _ (area.store _ (area.store _ (area.store _
    (area.store _ (Frame.refl _) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
  all_goals omega

structure RxPushed (x : View) (a ret : Addr) (y : View) : Prop where
  pc : y.pc = 0x209702
  sp : y.regs[4] = a
  bp : y.regs[5] = a+64
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = rxStack x a
  saved : RxSaved x.regs a ret y.ram
  frame : Frame (fun p => ¬ Window a.toNat 72 p) x.ram y.ram

theorem rxEnter (pc : x.pc = 0x2096f1) (sp : x.regs[4] = a+72) (area : Area a 80)
    (fetch : memLoad x.ram (a+72) 64 = ret) : Cert 8 x (RxPushed x a ret) := by
  have dec (b : Addr) : a+(b+8)-8 = a+b := by
    rw [← BitVec.add_assoc,BitVec.add_sub_cancel]
  have s72 : a+72#64-8#64 = a+64#64 := dec 64
  have s64 : a+64#64-8#64 = a+56#64 := dec 56
  have s56 : a+56#64-8#64 = a+48#64 := dec 48
  have s48 : a+48#64-8#64 = a+40#64 := dec 40
  have s40 : a+40#64-8#64 = a+32#64 := dec 32
  have s32 : a+32#64-8#64 = a+24#64 := dec 24
  apply Cert.atPc pc
  slot_step ip2096f1 with [sp,s72]
  · exact area.inside.sub 64 8 (by decide)
  slot_step ip2096f2 with []
  slot_step ip2096f5 with [s64]
  · exact area.inside.sub 56 8 (by decide)
  slot_step ip2096f7 with [s56]
  · exact area.inside.sub 48 8 (by decide)
  slot_step ip2096f9 with [s48]
  · exact area.inside.sub 40 8 (by decide)
  slot_step ip2096fb with [s40]
  · exact area.inside.sub 32 8 (by decide)
  slot_step ip2096fd with [s32]
  · exact area.inside.sub 24 8 (by decide)
  slot_step ip2096fe with [BitVec.add_sub_cancel]
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,rxSaved area fetch,rxFrame x area⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

structure RxRestored (r : Regs) (top dest : Addr) (x y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = top
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  r12 : y.regs[12] = r[12]
  r13 : y.regs[13] = r[13]
  r14 : y.regs[14] = r[14]
  r15 : y.regs[15] = r[15]
  value : y.regs[0] = x.regs[0]
  keep : KeepsRegs [3,4,5,12,13,14,15] x.regs y.regs
  ram : y.ram = x.ram

theorem rxExit (pc : x.pc = 0x20988f) (sp : x.regs[4] = a) (area : Area a 80)
    (target : ret.toNat < 2^30) (h : RxSaved r a ret x.ram) :
    Cert 8 x (RxRestored r (a+80) ret x) := by
  have src := area.inside.mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip20988f with [sp]
  slot_step ip209893 with [BitVec.add_assoc]
  · exact src.sub 24 8 (by decide)
  slot_step ip209894 with [BitVec.add_assoc]
  · exact src.sub 32 8 (by decide)
  slot_step ip209896 with [BitVec.add_assoc]
  · exact src.sub 40 8 (by decide)
  slot_step ip209898 with [BitVec.add_assoc]
  · exact src.sub 48 8 (by decide)
  slot_step ip20989a with [BitVec.add_assoc]
  · exact src.sub 56 8 (by decide)
  slot_step ip20989c with [BitVec.add_assoc]
  · exact src.sub 64 8 (by decide)
  refine Cert.retTo ip20989d ret target rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact src.sub 72 8 (by decide)
  · exact h.fetch
  apply Cert.done
  refine ⟨rfl,by simp [BitVec.add_assoc],?_,?_,?_,?_,?_,?_,by simp,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.bp
  · simpa using h.r12
  · simpa using h.r13
  · simpa using h.r14
  · simpa using h.r15
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,
    Ne.symm keep.2.2.2.2.1,Ne.symm keep.2.2.2.2.2.1,Ne.symm keep.2.2.2.2.2.2]

end Kernel.Proofs.Direct.SlotModel.DwordCompare
