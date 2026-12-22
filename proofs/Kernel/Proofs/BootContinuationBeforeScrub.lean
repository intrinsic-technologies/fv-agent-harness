import Kernel.Proofs.ColdGuardPagingNicFiles
import Kernel.Proofs.EntryRestoreHandoffRoles
import Kernel.Proofs.UserRunTables
import Kernel.Proofs.PortCodecResetPC
import Kernel.Proofs.RunGuardLaunch
import Kernel.Proofs.NicExecHostTicks
import Kernel.Proofs.RunGuardReset

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model : PlatformState}

theorem resetPlan (hb : Booted pin w e model) (sig : SignalSchedule) :
    Resume.Plan e sig (Assembly.Tick w e sig model) 0 model (ResetAt w e sig model) := by
  have hist := planPairedWith (w := w)
    (H := Span e sig (PortCodec.KernelEarly w e sig) 0 model)
    (PortCodec.bootResetPC hb sig) (.zero _ _)
    (fun edge step past => ⟨step.2.2,past.snoc edge step⟩)
  apply (hist.map (Q := Assembly.Tick w e sig model) (fun _ _ _ _ _ step => step.1.tick)).weaken
  rintro k c ⟨post,path⟩
  obtain ⟨cov,state,_⟩ := path.traced (b₀ := model) rfl covered_zero
  obtain ⟨_,_,_,_,_,_,_,reset,_⟩ := post.1
  exact ⟨path,state,cov,post,post.mac.1.tables hb,(FlowCert.resetCases reset).1⟩

end Kernel.Proofs.Direct.BootPair
