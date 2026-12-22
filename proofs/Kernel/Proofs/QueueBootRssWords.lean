import Kernel.Proofs.NicExecCommandHistory
import Kernel.Proofs.NicExecRssLink
import Kernel.Proofs.QueueBootTxSeat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {t start i k : Nat} {regs r : Regs}

theorem rssWords (c : NicExec.Admin.Cursor w e sig b t regs start 10 i x)
    (post : NicExec.Queue.PostedRss w e sig b r i x k z) :
    NicBar.TxSeat z := by
  have first : EgressRun.TxWords x.cpu.external 0 :=
    ⟨c.caller.counters.txHead,c.caller.counters.txTail⟩
  have seat : NicBar.TxSeat x := .ofLayout c.pre.layout first
  exact seat.keep post.control.same post.txFrame

end Kernel.Proofs.Direct.RunGuardCold
