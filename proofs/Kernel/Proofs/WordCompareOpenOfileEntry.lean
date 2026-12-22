import Kernel.Proofs.WordCompareOpenOfileScan
import Kernel.Proofs.FsRecoveryInodeEntry

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe ForkTables
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr)
open Direct.FsRecovery.Inode (scale refs_ea saved)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x y : View} {i j : Nat}

def push (x : View) := saved x.ram 0x123fec8 x.regs[5]

structure Entry (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = 0x202180
  kind : y.regs[1] = 0 ∨ y.regs[1] = 1
  sp : y.regs[4] = 0x123fec0
  refAddr : y.regs[8] = inodeAddr i + 32
  ptr : y.regs[9] = ofileAddr 0
  idx : y.regs[10] = 0
  keep : KeepsRegs [0,1,4,5,8,9,10,11] x.regs y.regs
  ram : y.ram = push x

theorem readPush (x : View) (hj : j < 128) :
    memLoad (push x) (ofileAddr j) 32 = memLoad x.ram (ofileAddr j) 32 := by
  have := ofileAddr_nat j hj
  unfold push saved
  rw [read_past]
  unfold Separate
  rw [show ((0x123fec8 : Addr)-8).toNat = 0x123fec0 by decide]
  omega

theorem scanPush (x : View) (k : Nat) (count : j+k = 128) :
    scanCost (push x) j k = scanCost x.ram j k ∧
      firstUnused (push x) j k = firstUnused x.ram j k := by
  induction k generalizing j with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨cost,found⟩ := ih (j := j+1) (by omega)
    rw [scanCost,scanCost,firstUnused,firstUnused,readPush x (by omega),cost,found]
    exact ⟨rfl,rfl⟩

theorem search (start : Entry x i y) :
    Cert (scanCost x.ram 0 128) y (Found y (firstUnused x.ram 0 128)) := by
  have check := scan (x := y) (j := 0) 128 rfl start.pc start.ptr start.idx
  obtain ⟨cost,found⟩ := scanPush x (j := 0) 128 rfl
  rw [start.ram,cost,found] at check
  exact check

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
