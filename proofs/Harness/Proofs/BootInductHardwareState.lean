import Harness.Proofs.IrqCoreFaultRules
import Harness.Proofs.IrqPhysicalReady
import Harness.Proofs.IrqCsReads
import Harness.Proofs.TrapSysret

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.BootInduct
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Harness.Spec.Runtime
open Device Low Low.Irq
open scoped X86.Machine.Hardware
variable {r : JobChannel.HTTPS.Agent.KernelRun} {k : Nat} {s t : RamState}

def codeCache (a : BitVec 16) : Segment :=
  mkBootSeg a (if a = 8 then 0x00AF9B000000FFFF else 0x00AFFB000000FFFF)
    0 true false true false

def stackCache (a : BitVec 16) : Segment :=
  if a = 0 then mkBootSeg 0 0 0 false true false false
  else mkBootSeg a (if a = 0x10 then 0x00CF93000000FFFF else 0x00CFF3000000FFFF)
    0 true true false false

end JobChannel.HTTPS.Agent.BootInduct
