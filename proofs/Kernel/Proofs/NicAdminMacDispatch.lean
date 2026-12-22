import Kernel.Proofs.NicAdminMacDuring
import Kernel.Proofs.NicAdminMacNmi
import Kernel.Proofs.AssemblyRun
import Kernel.Proofs.RunNmiAtUser
import Kernel.Proofs.SlotModelHistoryCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l : Nat} {o r : StepObs} {i : Fin 16} {ip : Addr}

theorem Continuing.getpid (pre : Continuing w e sig b k)
    (hb : Booted pin w e b) (hist : MacLog.At w e sig b k)
    (src : AtDispatchEntry w e sig b j i ip k a)
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    Resume.PrefixPlan e sig (fun t x y obs =>
      Assembly.Tick w e sig b t x y obs ∧ MacLog.Checks w e sig b t) k a
      (fun t z => History.Scheduled w e sig b j i ip k a 202
        (History.pid (traceWith e sig b) j i) t z ∧
        WordAt z.cpu.external (Schedule.procTF i + 112) (History.pid (traceWith e sig b) j i) ∧
        Continuing w e sig b t ∧ MacLog.At w e sig b t) := by
  have raw := History.getpidPlan src hb.2.1 nr
  have logged := pre.prefix hb.1 hist src.covered src.state raw.toPrefix
    (fun h => ⟨h.request.beforeStore,h.request.kernel.live.quiet.2.2⟩)
  have full := logged.map (Q := fun t x y obs =>
    Assembly.Tick w e sig b t x y obs ∧ MacLog.Checks w e sig b t)
    (fun _ _ _ _ _ h => ⟨⟨h.1.request.kernel.priv.1,h.1.control,h.1.runEdge,h.1.modelReplay,
      .inl h.1.request.kernel.live.uart⟩,h.2⟩)
  exact full.weaken fun h => ⟨h.1,h.1.saved,h.2⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
