import Harness.Proofs.Window.Software

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

variable {a : Home} {live : Present} {size pos len : Nat} {m : Ram}

def cells (p : Address) (n : Nat) : List Address :=
  (List.range n).map fun i => p + BitVec.ofNat 64 i

open X86.Machine.Bindings.PhysicalAccess

end JobChannel.Startup.Window
