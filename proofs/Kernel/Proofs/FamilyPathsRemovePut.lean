import Kernel.Proofs.FamilyPathsRemoveEdit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (poolWords RuntimeTables)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j : Nat} {w : InitialWorld}

def putRam (m : Ram) (j : Nat) := memStore (detached m j) 0x123fef8 0x2048e1#64

structure Put (rs : Regs) (m : Ram) (j : Nat) (y : View) : Prop where
  pc : y.pc = 0x2032e0
  sp : y.regs[4] = 0x123fef8
  bp : y.regs[5] = 0x123ff10
  arg : y.regs[7].setWidth 32 = BitVec.ofNat 32 j
  stride : y.regs[15] = rs[15]
  ram : y.ram = putRam m j

theorem Selected.invokePut (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x2048d1)
    (hi : j < 256) : PhysicalJournal.Cert (1+1) x (Put rs m j) := by
  refine (h.detach pc hi).bind (m := 1) ?_
  rintro y ⟨rip,sel⟩
  have idx : y.regs[7] = (BitVec.ofNat 32 j).setWidth 64 := sel.index
  have sp : y.sp - 8 = 0x123fef8#64 := by simp [View.sp,View.reg,sel.sp]
  refine AvoidCert.call (markOther _ _ ip2048dc rfl unchanged rfl) 0x2032e0 0x2048e1
    (by decide +kernel) rfl (by decide) rip ?_ ?_ ?_
  · rw [sp]
    slot_guard []
  · rw [sp]
    exact PhysicalJournal.above (by decide) (by decide)
  rw [sp]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  all_goals simp [View.put,sel.bp,idx,sel.stride,sel.ram,putRam]

def putCost (m : Ram) (j : Nat) :=
  Direct.FsRecovery.Inode.cost (putRam m j) 0x123fef8 0x123ff10 j

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
