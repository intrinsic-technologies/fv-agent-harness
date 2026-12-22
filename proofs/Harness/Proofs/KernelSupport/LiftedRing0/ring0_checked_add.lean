import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace Harness.Proofs.KernelSupport.LiftedRing0.Fn.ring0_checked_add

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

def code : FuncCode where
  bytes := [0x55, 0x48, 0x89, 0xE5, 0x48, 0x01, 0xF7, 0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0x0F,
    0x43, 0xC7, 0x5D, 0xC3]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 3), (0x7, 7), (0xe, 4), (0x12, 1), (0x13, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x7 .nil .nil) (.node 0x12 .nil .nil)) (.node 0x4
    (.node 0xe .nil .nil) (.node 0x13 .nil .nil)))
  firsts := (.node 0x0 .nil .nil)

end Harness.Proofs.KernelSupport.LiftedRing0.Fn.ring0_checked_add
