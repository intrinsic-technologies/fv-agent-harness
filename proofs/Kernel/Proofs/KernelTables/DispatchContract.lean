import Kernel.Proofs.FieldRegions
import X86Proofs.Program.Compose

set_option autoImplicit false

namespace Kernel.Proofs.KernelObjects.Dispatch

open X86 X86.Machine X86.UserProcess X86Proofs

structure ArgRegs where
  rdi : BitVec 64
  rsi : BitVec 64
  rdx : BitVec 64
  rcx : BitVec 64
  r8 : BitVec 64
  r9 : BitVec 64
  rsp : BitVec 64
  low : BitVec 64

def SysArgs (mem : Ram) (a a' : ArgRegs) : Prop :=
  a'.rdi = a.rdi ∧ a'.rsi = memLoad mem (a.rdi + 0x248) 64 ∧
    a'.rdx = memLoad mem (a.rdi + 0x250) 64 ∧ a'.rcx = memLoad mem (a.rdi + 0x258) 64 ∧
    (memLoad mem (a.rdi + 0x270) 64 = 19 →
      a'.r8 = memLoad mem (a.rdi + 0x228) 64 ∧ a'.r9 = memLoad mem (a.rdi + 0x238) 64) ∧
    a'.rsp = a.rsp ∧ a'.low = a.low

abbrev kBlock : BitVec 64 := 0x4000000000000000

def stateAddr (slot : BitVec 32) : BitVec 64 := BitVec.setWidth 64 slot * 0x390 + 0x20d4c0

def tfRaxAddr (slot : BitVec 32) : BitVec 64 := BitVec.setWidth 64 slot * 0x390 + 0x20d480

def dispatchStore (slot : BitVec 32) (r : BitVec 64) (m : Ram) : Ram :=
  if memLoad m (stateAddr slot) 32 = 1 then
    (if r = kBlock ∧ memLoad m (tfRaxAddr slot) 64 ≠ 6 then memStore m (stateAddr slot) (2 : BitVec 32)
     else memStore m (tfRaxAddr slot) r)
  else m

end Kernel.Proofs.KernelObjects.Dispatch
