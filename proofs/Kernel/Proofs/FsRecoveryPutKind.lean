import Kernel.Proofs.FsRecoveryPutRefs

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {x : View} {j : Fin 128} {v : BitVec 32}

def tag (m : Ram) (j : Fin 128) := memLoad m (fileField j 4) 32
def obj (m : Ram) (j : Fin 128) := memLoad m (fileField j 8) 32

def kindTarget (v : BitVec 32) : Addr :=
  if condHolds 2#4 (cmpSpec ((v.setWidth 64 + 0xffffffffffffffff#64).setWidth 32) 2#32)
    then 0x20225b#64 else 0x20221d#64

theorem tag_file : kindTarget 1 = 0x20225b := by decide +kernel
theorem tag_dir : kindTarget 2 = 0x20225b := by decide +kernel
theorem tag_read : kindTarget 3 = 0x20221d := by decide +kernel
theorem tag_write : kindTarget 4 = 0x20221d := by decide +kernel

structure Tagged (x : View) (j : Fin 128) (y : View) : Prop where
  pc : y.pc = kindTarget (tag x.ram j)
  ptr : y.regs[3] = fileField j 4
  rcx : y.regs[1] = (tag x.ram j).setWidth 64
  keep : KeepsRegs [1,2,3] x.regs y.regs
  ram : y.ram = x.ram

theorem inspect (pc : x.pc = 0x202206) (row : x.regs[0] = BitVec.ofNat 64 (3*j.val)) :
    Cert 5 x (Tagged x j) := by
  apply Cert.atPc pc
  slot_step ip202206 with [row,kind_ea]
  slot_step ip20220e with [row,kind_ea]
  · exact (file j (by decide : 4 ≤ 8)).mono fun _ => Workspace.input
  slot_step ip202215 with [Direct.PrepMap.lea32,leaSpec]
  slot_step ip202218 with [zext32_low]
  refine Cert.jcc ip20221b 0x20225b 0x20221d (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp only [kindTarget,tag]
    all_goals
      apply ite_congr
      · congr 6
      · intro; rfl
      · intro; rfl
  · simp
  · simp [tag]
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem isReader (pc : x.pc = 0x20221d) (rcx : x.regs[1] = v.setWidth 64) :
    Cert 2 x (fun y => y.pc = (if v = 3 then 0x202276 else 0x202222) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip20221d with [rcx,zext32_low]
  refine Cert.jcc ip202220 0x202276 0x202222 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  change (if (cmpSpec v 3).ZF then _ else _) = _
  simp [cmpSpec_ZF]

theorem writer (pc : x.pc = 0x202222) (rcx : x.regs[1] = 4) :
    Cert 2 x (fun y => y.pc = 0x20222b ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip202222 with [rcx]
  refine Cert.jcc32 ip202225 0x2022ad 0x20222b (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  exact ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
