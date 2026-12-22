import Kernel.Proofs.HighCopy
import Kernel.Proofs.HighCopyHugeLoop
import Kernel.Proofs.HighCopyPool

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open HighCert (Track)
variable {x y : View} {s ret dst d : Addr} {u : Fin 16} {j i : Nat} {k : Fin 512}

theorem zero_called (call : Cert 1 x (ZeroCalled s ret dst d x)) (sp : x.regs[4] = s+16) :
    HighCert.Cert 2061 x (Zeroed s ret dst d x) :=
  (Track.ofDirect call).bind (k := 2060) fun _ c =>
    (kzero_page c.entry).weaken fun _ post => c.finish sp post

structure HugePost (s : Addr) (u : Fin 16) (p : Addr) (x y : View) : Prop where
  pc : y.pc = 0x207a40
  base : y.regs[12] = p
  sp : y.regs[4] = s+16
  count : y.regs[13] = 0x1ff000
  regs : KeepsRegs [0,1,7,13] x.regs y.regs
  cleared : Bytes y.ram p.toNat hugePageSize (fun _ => 0)
  frame : Frame (offCall s p hugePageSize) x.ram y.ram
  back : UserRun.SlotBacked y.ram u
  keep : ∀ q, (peek x.ram q).isSome → (peek y.ram q).isSome

end Kernel.Proofs.Direct.HighCopy
