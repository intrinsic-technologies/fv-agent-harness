import Kernel.Proofs.UserAllocRunMunmapEntry
import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open ProcessRun (entryAddr RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {x y : View} {i : Fin 16} {m n : Ram}

theorem dispatch_header (sp : x.regs[4] = 0x123ff18)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) : Header 0x123ff10 0x200cae x :=
  ⟨sp,by direct_bounds,by decide,ret⟩

structure WrapperPost (i : Fin 16) (x y : View) : Prop where
  regs : KeepsRegs [0,4] x.regs y.regs
  frame : Frame (fun p => ¬ Window 0x123ff10 8 p) x.ram y.ram
  proc : y.regs[7] = entryAddr i
  exit : if x.regs[6].toNat % 4096 = 0 ∧ x.regs[2] ≠ 0 then
    y.pc = 0x20ba90 ∧ y.regs[4] = 0x123ff18 ∧ memLoad y.ram 0x123ff18 64 = 0x200cae
  else
    y.pc = 0x200cae ∧ y.regs[4] = 0x123ff20 ∧ y.regs[0] = 0xffffffffffffffea

end Kernel.Proofs.Direct.UserAlloc
