import Kernel.Proofs.ProcessRunExitSites
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

slot_rule ProcessRun.ip200f70
slot_rule ProcessRun.ip200f71
slot_rule ProcessRun.ip200f74
slot_rule ProcessRun.ip200f76
slot_rule ProcessRun.ip200f78
slot_rule ProcessRun.ip200f79
slot_rule ProcessRun.ip201077
slot_rule ProcessRun.ip20107b
slot_rule ProcessRun.ip20107c
slot_rule ProcessRun.ip20107e
slot_rule ProcessRun.ip201080
slot_rule ProcessRun.ip201081

variable {a ret : Addr} {x y : View} {r : Regs} {m n : Ram}

def exitStack (x : View) (a : Addr) :=
  memStore (memStore (memStore (memStore (memStore x.ram
    (a+32) x.regs[5]) (a+24) x.regs[15]) (a+16) x.regs[14]) (a+8) x.regs[3]) a x.regs[0]

structure ExitSaved (r : Regs) (a ret : Addr) (m : Ram) : Prop where
  bx : memLoad m (a+8) 64 = r[3]
  r14 : memLoad m (a+16) 64 = r[14]
  r15 : memLoad m (a+24) 64 = r[15]
  bp : memLoad m (a+32) 64 = r[5]
  fetch : memLoad m (a+40) 64 = ret

structure ExitArea (a : Addr) : Prop where
  lo : 0x1220000 ≤ a.toNat
  hi : a.toNat + 48 ≤ 0x1240000

theorem ExitArea.inside (h : ExitArea a) : Inside Workspace a 48 :=
  ⟨Nat.le_trans h.hi (by decide),Nat.le_trans (by decide) h.lo,
    fun _ p q => .inr (.inl ⟨Nat.le_trans h.lo p,Nat.lt_of_lt_of_le q h.hi⟩)⟩

theorem ExitSaved.frame (h : ExitSaved r a ret m) (area : ExitArea a)
    (fr : Frame (Window a.toNat 48) m n) : ExitSaved r a ret n := by
  have safe : Inside (Window a.toNat 48) a 48 :=
    ⟨area.inside.1,area.inside.2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(fr.load (a := a+8) (n := 64) (safe.sub 8 8 (by decide))).trans h.bx,
    (fr.load (a := a+16) (n := 64) (safe.sub 16 8 (by decide))).trans h.r14,
    (fr.load (a := a+24) (n := 64) (safe.sub 24 8 (by decide))).trans h.r15,
    (fr.load (a := a+32) (n := 64) (safe.sub 32 8 (by decide))).trans h.bp,
    (fr.load (a := a+40) (n := 64) (safe.sub 40 8 (by decide))).trans h.fetch⟩

theorem ExitArea.saved (area : ExitArea a) (fetch : memLoad x.ram (a+40) 64 = ret) :
    ExitSaved x.regs a ret (exitStack x a) := by
  have hi := area.hi
  have e8 : (a+8#64).toNat = a.toNat+8 := addr_sum a 8 (by omega)
  have e16 : (a+16#64).toNat = a.toNat+16 := addr_sum a 16 (by omega)
  have e24 : (a+24#64).toNat = a.toNat+24 := addr_sum a 24 (by omega)
  have e32 : (a+32#64).toNat = a.toNat+32 := addr_sum a 32 (by omega)
  have e40 : (a+40#64).toNat = a.toNat+40 := addr_sum a 40 (by omega)
  constructor <;> simp (disch := first | decide +kernel | (unfold Separate; omega))
    [exitStack,read_back,read_past]
  exact fetch

structure ExitPushed (x : View) (a ret : Addr) (y : View) : Prop where
  pc : y.pc = 0x200f7a
  sp : y.regs[4] = a
  bp : y.regs[5] = a+32
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = exitStack x a
  saved : ExitSaved x.regs a ret y.ram

theorem exit_push (pc : x.pc = 0x200f70) (sp : x.regs[4] = a+40) (area : ExitArea a)
    (fetch : memLoad x.ram (a+40) 64 = ret) : Cert 6 x (ExitPushed x a ret) := by
  have s40 : a+40#64-8#64 = a+32#64 := by
    rw [show a+40#64 = a+32#64+8#64 from (BitVec.add_assoc a 32 8).symm,BitVec.add_sub_cancel]
  have s32 : a+32#64-8#64 = a+24#64 := by
    rw [show a+32#64 = a+24#64+8#64 from (BitVec.add_assoc a 24 8).symm,BitVec.add_sub_cancel]
  have s24 : a+24#64-8#64 = a+16#64 := by
    rw [show a+24#64 = a+16#64+8#64 from (BitVec.add_assoc a 16 8).symm,BitVec.add_sub_cancel]
  have s16 : a+16#64-8#64 = a+8#64 := by
    rw [show a+16#64 = a+8#64+8#64 from (BitVec.add_assoc a 8 8).symm,BitVec.add_sub_cancel]
  apply Cert.atPc pc
  slot_step ip200f70 with [sp,s40]
  · exact area.inside.sub 32 8 (by decide)
  slot_step ip200f71 with []
  slot_step ip200f74 with [s32]
  · exact area.inside.sub 24 8 (by decide)
  slot_step ip200f76 with [s24]
  · exact area.inside.sub 16 8 (by decide)
  slot_step ip200f78 with [s16]
  · exact area.inside.sub 8 8 (by decide)
  slot_step ip200f79 with [BitVec.add_sub_cancel]
  · simpa using area.inside.sub 0 8 (by decide)
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,area.saved fetch⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

structure ExitRestored (r : Regs) (a ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = a+48
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  r14 : y.regs[14] = r[14]
  r15 : y.regs[15] = r[15]
  keep : KeepsRegs [3,4,5,14,15] x.regs y.regs
  ram : y.ram = x.ram

theorem exit_restore (pc : x.pc = 0x201077) (sp : x.regs[4] = a) (area : ExitArea a)
    (target : ret.toNat < 2^30) (h : ExitSaved r a ret x.ram) :
    Cert 6 x (ExitRestored r a ret x) := by
  have src := area.inside.mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip201077 with [sp]
  slot_step ip20107b with [BitVec.add_assoc]
  · exact src.sub 8 8 (by decide)
  slot_step ip20107c with [BitVec.add_assoc]
  · exact src.sub 16 8 (by decide)
  slot_step ip20107e with [BitVec.add_assoc]
  · exact src.sub 24 8 (by decide)
  slot_step ip201080 with [BitVec.add_assoc]
  · exact src.sub 32 8 (by decide)
  refine Cert.retTo ip201081 ret target rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact src.sub 40 8 (by decide)
  · exact h.fetch
  apply Cert.done
  refine ⟨rfl,by simp [BitVec.add_assoc],?_,?_,?_,?_,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.bp
  · simpa using h.r14
  · simpa using h.r15
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,
    Ne.symm keep.2.2.2.1,Ne.symm keep.2.2.2.2]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
