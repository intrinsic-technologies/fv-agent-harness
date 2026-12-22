import Kernel.Proofs.RoleLoaderMapCalls

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure VecRegs (i : Fin 16) (x : View) : Prop extends StackRegs i 0x123fef0 x where
  ptr : x.regs[14] = 0x103fefff0

structure ArgLoop (i : Fin 16) (x : View) : Prop extends VecRegs i x where
  pc : x.pc = 0x2018b0
  argc : x.regs[0] = 1
  total : x.regs[2] = 1
  index : x.regs[6] = 0
  size : x.regs[1] = 8
  offset : memLoad x.ram 0x211b20 64 = 0

structure ArgDone (i : Fin 16) (x : View) : Prop extends VecRegs i x where
  pc : x.pc = 0x2018ca
  argc : x.regs[0] = 1
  total : x.regs[2] = 1

structure VecTail (i : Fin 16) (x : View) : Prop extends VecRegs i x where
  pc : x.pc = 0x20190d
  count : x.regs[1] = 2

def vecArgv (m : Ram) :=
  let m := memStore m 0x211c20 1#64
  let m := memStore m 0x211c28 0x103fefff0#64
  memStore m 0x211c30 0#64

variable {i : Fin 16} {r : Role} {x y z : View}

def vecZeros (m : Ram) :=
  let m := memStore m 0x211c38 0#64
  let m := memStore m 0x211c40 0#64
  memStore m 0x211c48 0#64

def vecPush (m : Ram) :=
  let m := memStore m 0x123ff10 0x103feffc0#64
  memStore m 0x123fef8 0x20195e#64

def vecRam (m : Ram) := vecPush (vecZeros (vecArgv m))

theorem vec_length (old : StatusFlags) (of af : Bool) (c : Nat) (v : Addr) :
    (shlSpec old of af c v).1 = v <<< c := rfl

end Kernel.Proofs.Direct.RoleLoader
