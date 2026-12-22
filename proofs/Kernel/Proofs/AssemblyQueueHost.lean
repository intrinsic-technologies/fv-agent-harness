import Kernel.Proofs.RunGuardHostCommands
import Kernel.Proofs.ServiceBootCoverage
import Kernel.Proofs.ServiceBootHost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z d a : PlatformState} {i j l u : Nat}

namespace RunGuardCold

theorem HostArmed.bootCoverage (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b) :
    BootCoverage e sig b j := by
  obtain ⟨_,_,host,_,_,first⟩ := out.first
  have pre := (out.reset.post.bootCoverage hb).extend out.reset.state out.reset.covered host.bootSpan
  obtain ⟨_,_,_,entry,_,_⟩ := host.call.history
  exact pre.extend host.call.cursor.state host.call.cursor.covers
    (first.signal.cover (host.before hb).2.1 (by rw [entry.ready.dev]; rfl)
      (by rw [entry.ready.dev]; rfl) (by decide) (DmaRun.SafeCommand.early 0))

theorem HostCut.bootCoverage (out : HostCut w e sig b j z l d) (hb : Booted pin w e b) :
    BootCoverage e sig b l := by
  obtain ⟨_,_,armed⟩ := out.origin
  obtain ⟨_,_,_,_,_,first⟩ := armed.first
  exact armed.prior.extendCoverage (armed.bootCoverage hb)
    (armed.prior.noBuffers.coverPoll first.armed.polling.ready
      (pollSpan (w := w) armed.prior.dma (out.path.map fun _ _ _ _ _ q => q.1)))

theorem HostDown.bootCoverage (out : HostDown w e sig b x l d u a)
    (hb : Booted pin w e b) (cut : HostCut w e sig b j z l d) :
    BootCoverage e sig b u :=
  cut.prior.extendCoverage (cut.bootCoverage hb)
    (cut.prior.noBuffers.coverPoll cut.armed.polling.ready
      (pollSpan (w := w) cut.prior.dma (out.exit.path.map fun _ _ _ _ _ q => .inl q.1)))

theorem AttrReply.bootCoverage (out : AttrReply w e sig b x l d u a)
    (hb : Booted pin w e b) (cut : HostCut w e sig b j z l d) :
    BootCoverage e sig b u := by
  obtain ⟨_,_,request,issued⟩ := out.replay
  have prep := cut.prior.noBuffers.coverPoll cut.armed.polling.ready
    (pollSpan (w := w) cut.prior.dma (request.path.map fun _ _ _ _ _ q => .inl q.1))
  exact cut.prior.extendCoverage (cut.bootCoverage hb) (prep.trans issued)

end RunGuardCold

end Kernel.Proofs.Direct
