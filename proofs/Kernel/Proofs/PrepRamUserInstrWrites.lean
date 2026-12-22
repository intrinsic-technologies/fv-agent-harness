import Kernel.Proofs.PrepRamUserInstrIndex

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Machine X86Proofs Kernel.Spec UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {s z : BusCpu} {i : Fin 16} {n : Nat}

def initial (s : BusCpu) := record s [] []
def stored (s : BusCpu) (ops : Stores) := record (afterStore s ops) ["store"] ops

theorem initial_apply (v : Prefix.Variant i s z) : (initial s).apply z = z := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem stored_apply (v : Prefix.Variant i s z) (ops : Stores) :
    (stored s ops).apply z = afterStore z ops := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

def Change.acc (d : Change) (x : BitVec n) : Change :=
  {d with regs := Vector.set d.regs (gprIndex 0) (mergeGPR n x d.regs[gprIndex 0])}

def Change.index (d : Change) (r : BitVec 5) (a k : Int) : Change :=
  {d with regs := Vector.set d.regs (gprIndex r) (bump a d.regs[gprIndex r] k)}

def Change.status (d : Change) (f : StatusFlags) : Change := {d with flags := f.store d.flags}

theorem flags_apply (d : Change) (z : BusCpu) : (d.apply z).RFLAGS = d.flags := rfl

theorem acc_apply (d : Change) (z : BusCpu) (x : BitVec n) :
    (Operand.reg 0 : Operand n).write (d.apply z) x = (d.acc x).apply z := by
  rw [Operand.write_reg_eq_set]
  rfl

theorem di_apply (d : Change) (z : BusCpu) (a k : Int) :
    stepDI (d.apply z) a k = (d.index 7 a k).apply z := by
  unfold stepDI rdi
  rw [Operand.read_reg64,Operand.write_reg64]
  rfl

theorem si_apply (d : Change) (z : BusCpu) (a k : Int) :
    stepSI (d.apply z) a k = (d.index 6 a k).apply z := by
  unfold stepSI rsi
  rw [Operand.read_reg64,Operand.write_reg64]
  rfl

theorem status_apply (d : Change) (z : BusCpu) (f : StatusFlags) :
    setFlags (d.apply z) f = (d.status f).apply z := rfl

end Kernel.Proofs.Direct.UserInstr.Strings
