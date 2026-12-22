import Kernel.Proofs.BootContinuationHighTrace
import Kernel.Proofs.BootContinuationNicCheck
import Kernel.Proofs.BootContinuationRamfs
import Kernel.Proofs.ColdGuardPagingNicFrame
import Kernel.Proofs.NicAdminProbeSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
open NicAdmin (Probe ResetPhase ResetPost ReadCheck)
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i j k n : Nat} {next : Addr} {phase : ResetPhase}
  {pc : Addr} {op : Form}

namespace BeforeRoles

theorem poll (pre : BeforeRoles w model b.cpu.external)
    (site : NicAdmin.LoadSite pc op) (he : EnvValid c6iMetalLayout e)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = pc) (guard : op.guard (view b)) :
    Resume.PlanCost e sig (Paired w e sig (NicAdmin.LoadCheck w e sig)) 1 i b (fun j c =>
      NicAdmin.LoadResult w e sig pc op i b j c ∧
      Frame (Registry.nicFixed w) b.cpu.external c.cpu.external ∧
      BeforeRoles w model c.cpu.external) := by
  have plan := site.plan (i := i) (sig := sig) he h.toReady h.dmaBacked ip guard
  apply (plan.history.map (Q := Paired w e sig (NicAdmin.LoadCheck w e sig))
    (fun _ _ _ _ _ q => ⟨q,q.modelReplay⟩)).weaken
  rintro _ _ ⟨path,_,out⟩
  have fr := path.fold (fun _ z => Frame (Registry.nicFixed w) b.cpu.external z.cpu.external)
    (Frame.refl _) (fun _ _ _ _ prior _ q => prior.trans q.registryFrame)
  exact ⟨out,fr,pre.frame h.cpu.world fr⟩

end BeforeRoles

end Kernel.Proofs.Direct.BootPair
