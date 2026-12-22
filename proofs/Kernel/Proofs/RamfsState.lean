import Kernel.Proofs.RamfsEntry
import Kernel.Proofs.RamfsSecret
import Kernel.Proofs.RamfsKey
import Kernel.Proofs.RamfsWork
import Kernel.Proofs.RamfsTail

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

structure Caller (len : Nat) (x : View) : Prop where
  pc : x.pc = 0x208025
  sp : x.regs[4] = 0x123ffe0
  bx : x.regs[3] = bump len
  limit : len ≤ 0x800000
  nodes : Bytes x.ram 0x222ae0 0x206800 (fun _ => 0)
  bitmap : Bytes x.ram 0x429300 0x200000 (fun _ => 0)

structure Installed (len : Nat) (m : Ram) : Prop where
  root : Root m
  secret : SecretNode m
  key : KeyNode m
  work : WorkNode m
  maps : Allocation.Maps ((len+4095)/4096) m
  size : memLoad m 0x226bb8 64 = bump len
  next : memLoad m 0x4292e0 64 = 5
  hint : memLoad m 0x4292e8 64 = 0
  published : memLoad m 0x4292f0 32 = 3
  rest : Bytes m 0x22ac80 0x1fe660 (fun _ => 0)

def metadata (p : Addr) : Prop :=
  Window 0x222ae0 0x206800 p ∨ Window 0x4292e0 20 p ∨ Allocation.Region p

def intact (p : Addr) : Prop :=
  ¬ Window 0x123ff80 96 p ∧ ¬ Window 0x222ae0 0x81a0 p ∧
  ¬ Window 0x4292e0 20 p ∧ ¬ Allocation.Region p

structure Post (len : Nat) (x y : View) : Prop where
  pc : y.pc = 0x20802d
  sp : y.regs[4] = 0x123ffe0
  bp : y.regs[5] = x.regs[5]
  bx : y.regs[3] = x.regs[3]
  upper : Paging.upper x.regs y.regs
  installed : Installed len y.ram
  frame : Frame intact x.ram y.ram

structure Actual (len : Nat) (x : View) (a : PlatformState) : Prop where
  pc : a.cpu.RIP = 0x20802d
  sp : a.cpu.GPR[4] = 0x123ffe0
  bp : a.cpu.GPR[5] = x.regs[5]
  bx : a.cpu.GPR[3] = x.regs[3]
  upper : Paging.upper x.regs a.cpu.GPR
  installed : Installed len a.cpu.external
  frame : Frame (fun p => Inputs p ∧ intact p) x.ram a.cpu.external

def cost (len : Nat) :=
  entryCost + (secretCost + (keyCost + (workCost + (tailCost len + 8))))

end Kernel.Proofs.Direct.Ramfs
