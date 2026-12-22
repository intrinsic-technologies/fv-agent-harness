import Kernel.Proofs.NicExecCommandWatch
import Kernel.Proofs.NicBarControlRun
import Kernel.Proofs.FlowCertAdminInputFrame
import Kernel.Proofs.NicAdminSubmitRun
import Kernel.Proofs.NicAdminSubmitWatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState} {o : StepObs} {h k : Nat}

variable {w : InitialWorld} {j : Nat}

theorem Watching.step (p : Watching h x) (edge : Edge e sig k x y o)
    (checked : Submit.PollEdge w e sig k x y o) :
    Watching h y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits ∧ EventTrace x y o := by
  obtain ⟨r,cpu,fr⟩ := checked.cpu
  exact p.service edge cpu checked.pre.live.quiet.2.2
    (fr.mono fun _ hp => hp.writable p.dma)
    (fr.mono fun _ hp => .inl (by rw [p.dma]; exact hp.dma))

theorem Watching.through (p : Watching h x) (path : Span e sig (Submit.PollEdge w e sig) k x j y) :
    Watching h y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits ∧
      Span e sig (fun _ => EventTrace) k x j y := by
  refine path.fold (fun l z => Watching h z ∧ z.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits ∧
    Span e sig (fun _ => EventTrace) k x l z) ⟨p,rfl,.zero _ _⟩ ?_
  rintro l u v obs ⟨pre,credits,trace⟩ edge chk
  obtain ⟨after,same,ev⟩ := pre.step edge chk
  exact ⟨after,same.trans credits,trace.snoc edge ev⟩

theorem Watching.returned {s a dst ret : Addr} (p : Watching h y)
    (call : Submit.CallReturned w e s a dst ret h x y) (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) :
    EventState 0 false y ∧ LayoutAt (h+1) y.nic.dev ∧ payload h y.cpu.external := by
  obtain ⟨head,ok,idle⟩ := call.clean (by have := p.hi; omega) ax
  have q := p.state.inactive
  exact ⟨⟨p.dma,⟨q.read,idle,q.tail,q.pending⟩,p.ring,p.aenq,p.state.programmed⟩,
    p.state.clean head ok⟩

end Kernel.Proofs.Direct.NicExec.Admin
