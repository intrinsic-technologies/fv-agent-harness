import Kernel.Proofs.ColdGuardPagingNicFailure
import Kernel.Proofs.RunNmiInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions
open RunNmi (During)
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model a b c : PlatformState} {p l i j k : Nat}

theorem resetCases (post : BootPair.ResetOrReport w e sig model l a i b j c) :
    NicExec.Serial w e sig model j c ∧
    ((RunMac.Cursor w e sig model j c ∧ ∃ u d, NicExec.AdminStart w e sig u d j c) ∨
     ∃ d, NicExec.AtReport w e sig model d a.cpu.GPR false (NicExec.failureCode (view d)) j c) := by
  obtain ⟨_,_,_,pre⟩ := post.report
  refine ⟨pre.serial,?_⟩
  rcases post.exit with ⟨branch,pc⟩ | ⟨_,d,_,_,_,report⟩
  · obtain ⟨_,_,_,state⟩ := branch.state
    rcases branch.exit with ⟨u,d,_,_,_,_,_,_,start⟩ | ⟨_,_,fail⟩
    · exact .inl ⟨state.mac,u,d,start⟩
    have bad : (0x2098a0 : Addr) = 0x208ed0 := pc.symm.trans fail
    contradiction
  · exact .inr ⟨d,report⟩

end Kernel.Proofs.Direct.FlowCert
