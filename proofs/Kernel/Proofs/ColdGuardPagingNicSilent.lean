import Kernel.Proofs.NicAdminExchange
import Kernel.Proofs.NicExecStopBar

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat} {next : Addr} {q : NicAdmin.Probe}

theorem NicExec.ResetWrite.silent (cmd : NicExec.ResetWrite w e sig next i b j c)
    (active : ∃ q : NicAdmin.Probe, q.Active b) : Span e sig NicAdmin.Silent i b j c := by
  obtain ⟨q,act⟩ := active
  obtain ⟨k,a,o,rfl,path,_,_,edge,ret⟩ := cmd.issued.last
  obtain ⟨pre,_,silent⟩ := act.quiet_span (path.map fun _ _ _ _ _ step => step.quiet)
  have one : o.mmioWrites = [⟨Reg.devCtl,1⟩] := ret.trigger (by decide)
  have raised := (raised_fields (sig k) a).1
  have pending : (raiseSignal (sig k) a).nic.dev.ctrl.txPending = [] := by
    rw [raised]
    exact pre.pending_empty
  have queues := pre.poll.quiet
  refine silent.snoc edge (NicAdmin.silent_raise _
    ((NicAdmin.begin_reset edge ret.ram pending one).2.2 ?_))
  rw [raised]
  exact ⟨queues.tx,queues.rx⟩

end Kernel.Proofs.Direct
