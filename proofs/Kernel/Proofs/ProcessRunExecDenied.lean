import Kernel.Proofs.ProcessRunDenial
import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def execStack (rs : Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff10 rs[5]) 0x123ff08 rs[15]) 0x123ff00 rs[14])
    0x123fef8 rs[13]) 0x123fef0 rs[12]) 0x123fee8 rs[3]

theorem execStack_frame (rs : Regs) (m : Ram) :
    Frame (fun p => ¬ Window 0x123fee8 48 p) m (execStack rs m) := by
  direct_frame [execStack]

theorem execStack_roles (rs : Regs) (m : Ram) : Frame RoleBytes m (execStack rs m) := by
  apply (execStack_frame rs m).mono
  rintro p ⟨i,h⟩ hp
  unfold Window at h hp
  omega

structure ExecSetup (rs : Regs) (m : Ram) (y : View) : Prop where
  sp : y.regs[4] = 0x123fea0
  bp : y.regs[5] = 0x123ff10
  keep : KeepsRegs [4,5] rs y.regs
  ram : y.ram = execStack rs m

end Kernel.Proofs.Direct.ProcessRun
