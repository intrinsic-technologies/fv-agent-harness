import Kernel.Proofs.SysCallDup2Release
import Kernel.Proofs.FsSyscallOfilePut

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP Room ofilePutAvoid putCost putMemory
  PutEffect UsedAt)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p : Fin 16} {s : Addr} {j : Fin 128} {words : Nat} {y z : View} {U : Fin 4 → Prop}

structure Put (s : Addr) (j : Fin 128) (words : Nat) (y z u : View) : Prop where
  pc : u.pc = 0x202e96
  sp : u.regs[4] = s
  di : u.regs[7] = y.regs[7]
  dx : u.regs[2] = y.regs[2]
  keep : KeepsRegs [0,1,2,4,6,7] z.regs u.regs
  effect : PutEffect z.ram (s-8) z.regs[5] z.regs[3] j words u.ram

theorem invoke (c : Calling s p j y z) (live : (openFile z.ram j).refs ≠ 0)
    (tables : FdTables z.ram) (hw : words ≤ 0x40000) (inv : RamfsInv words z.ram)
    (st : Room (s-8) 40)
    (keep : ∀ q, U q → UsedAt (putMemory z.ram (s-8) z.regs[5] z.regs[3] j) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U)
      (putCost z.ram (s-8) z.regs[5] z.regs[3] j + 2) z (Put s j words y z) := by
  have ret : memLoad z.ram (s-8) 64 = 0x202e90 := by
    rw [c.ram]
    exact Kernel.Proofs.KernelObjects.Ramfs.memLoad_memStore_same64 _ _ _
  refine AvoidCert.bind (ofilePutAvoid (U := U) live tables hw inv st (by decide) c.pc c.sp c.arg
    ret keep) ?_
  intro u hu
  apply AvoidCert.atPc hu.pc
  slot_avoid_step (mark _ _ ip202e90 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202e93 rfl unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,hu.effect⟩
  · simpa using hu.sp.trans (BitVec.sub_add_cancel s 8)
  · simpa using (hu.keep 15 (by decide) (by decide)).trans c.r15
  · simpa using (hu.keep 12 (by decide) (by decide)).trans c.r12
  · intro k hk ne
    simp at ne
    obtain ⟨a,b,c,d,e,f⟩ := ne
    simp [Ne.symm c,Ne.symm f]
    exact hu.keep k hk (by simp; omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
