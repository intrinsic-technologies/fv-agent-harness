import Kernel.Proofs.SysCallDup2ReleaseLoads

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.FsRun (Balanced)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP Room putCost putMemory
  PutEffect PutFixed)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags Stack Caller)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {x y : View} {p : Fin 16} {ret : Addr} {words : Nat}

def callRam (x y : View) (p : Fin 16) : Ram :=
  memStore (Fcntl.put (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) p x.regs[2] 0 0)
    ((x.regs[4]-40)-8) (0x202e90 : Addr)

def releaseCost (x y : View) (p : Fin 16) (j : Fin 128) : Nat :=
  6 + (3 + (4 + (3 + (7 + ((putCost (callRam x y p) ((x.regs[4]-40)-8) ((x.regs[4]-40)+32)
    ((file y.ram p y.regs[6]).setWidth 64) j + 2) + (4 + 6))))))

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
