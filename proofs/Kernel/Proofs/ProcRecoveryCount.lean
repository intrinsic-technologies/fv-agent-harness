import Kernel.Proofs.FsRecoveryForms
import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.PrepPciRegs
import Kernel.Proofs.BranchNear
import Kernel.Proofs.Loop
import Kernel.Proofs.KernelTables.ImageElf

namespace Kernel.Proofs.Direct.ProcRecovery.Count
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
open FsRecovery.Form16
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem ip205ff6 : Site 0x205ff6 (read16X 0x44 6 (.rip 0x4235ba)) :=
  ⟨read16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    read16X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip205ffe : Site 0x205ffe (PrepMap.lea32X 0x41 0 (.base 14 (.d8 0xef))) :=
  ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206002 : Site 0x206002 (PrepPci.cmpAx 0xf0) :=
  ⟨PrepPci.cmpAx_ok _,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip206006 : Site 0x206006 (Form.jcc32 2 0x18c) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

def value (m : Ram) := memLoad m 0x6295b8 16

def rejects (ph : BitVec 16) :=
  condHolds 2 (cmpSpec ((((ph.setWidth 64 + 0xffffffffffffffef).setWidth 32).setWidth 64).setWidth 16)
    0xfff0)

theorem accepted_iff (ph : BitVec 16) :
    rejects ph = false ↔ 1 ≤ ph.toNat ∧ ph.toNat ≤ 16 := by
  rw [rejects,condHolds_2,cmpSpec_CF,decide_eq_false_iff_not,← phnum_range_iff_eval]
  bv_omega

structure Post (x y : View) : Prop where
  pc : y.pc = if rejects (value x.ram) then 0x206198 else 0x20600c
  count : y.regs[14] = (value x.ram).setWidth 64
  regs : KeepsRegs [0,14] x.regs y.regs
  mem : y.ram = x.ram

structure Loaded (x y : View) : Prop where
  pc : y.pc = 0x205ffe
  count : y.regs[14] = (value x.ram).setWidth 64
  regs : KeepsRegs [0,14] x.regs y.regs
  mem : y.ram = x.ram

theorem area : Inside Inputs 0x6295b8 2 := by direct_bounds

theorem load {x : View} (ip : x.pc = 0x205ff6) : Cert 1 x (Loaded x) := by
  have a : x.pc + 8 + (0x4235ba#32).signExtend 64 = 0x6295b8 := by rw [ip]; decide
  refine Cert.issue ip205ff6 ip ?_ fun _ => ?_
  · change Inside Inputs (x.pc + 8 + (0x4235ba#32).signExtend 64) 2
    rw [a]; exact area
  change Cert 0 ⟨x.pc+8,x.put 14 ((memLoad x.ram
    (x.pc + 8 + (0x4235ba#32).signExtend 64) 16).setWidth 64),x.flags,x.ram⟩ (Loaded x)
  rw [a,ip]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [View.put,value]
  · intro j hj keep
    simp at keep
    simp [View.put,Ne.symm keep.2]

theorem branch {x y : View} (h : Loaded x y) : Cert 3 y (Post x) := by
  apply Cert.atPc h.pc
  reg_step ip205ffe with [PrepMap.lea32X,leaSpec]
  reg_step ip206002 with [PrepPci.cmpAx]
  direct_jcc32 ip206006 to 0x206198 else 0x20600c
  apply Cert.done
  refine ⟨?_,?_,h.regs.trans ?_,h.mem⟩
  · simp [rejects,h.count] <;> congr 5
  · simpa using h.count
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1]

theorem run {x : View} (ip : x.pc = 0x205ff6) : Cert 4 x (Post x) :=
  (load ip).bind (m := 3) fun _ h => branch h

end Kernel.Proofs.Direct.ProcRecovery.Count
