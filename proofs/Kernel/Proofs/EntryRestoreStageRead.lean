import Kernel.Proofs.EntryRestoreRepStaging
import Kernel.Proofs.ByteMoves
import X86Proofs.Instructions.Or.Generated.RM.Step

namespace Kernel.Proofs.Direct.EntryRestore.StageRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

irq_rule X86Proofs.or_r_m_step_data

def book (k bits : Nat) (s : X86.State Unit) : X86.State Unit :=
  let t := dataAccess (afterFetches (beforeFetch s) (k+1)) "load"
  residue {t with oracle := oracleSkip t.oracle bits, Branch_Taken := false, Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 k)}

end Kernel.Proofs.Direct.EntryRestore.StageRead
