import Kernel.Proofs.EntryRestoreStringDevices
import Kernel.Proofs.ColdGuardPagingNicTriggers
import Kernel.Proofs.NicAdminProbeSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Service Kernel.Proofs.Registry NicAdmin
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i k n : Nat} {b a : PlatformState} {R : Resume.Post}

theorem barPlan (path : Resume.PlanCost e sig (NicBar.Checked w e sig) n i b R)
    (free : b.cpu.Event_Blocked.NMI_BLOCKED = false) (no : PC.skip b) :
    Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) n i b
      (fun j c => StringStep b c ∧ R j c) := by
  apply (NicBar.protectCost path.history free no).weaken
  rintro _ _ ⟨span,_,post⟩
  exact ⟨through span (fun _ _ _ _ h => bar h),post⟩

theorem trigger {q : Probe} {pc next base : Addr} {reg : BitVec 5} {tag : Fin 32}
    (pre : Probe.AtTrigger w e sig q pc tag i b k a) (step : StringStep b a)
    (site : NicBar.At pc next reg base Reg.mmioRead (.reg 1))
    (he : EnvValid c6iMetalLayout e) (addr : (view a).reg reg = base) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 1 k a
      (fun j c => StringStep b c ∧ Probe.Sent w e sig q next tag i b j c) := by
  have send := Probe.issue (q := q) (sig := sig) (i := k) site he pre.ready pre.pc addr
    pre.dev pre.ptr pre.mark pre.ecx
  have plan := barPlan send pre.ready.cpu.free (fun eq => site.notExec (pre.pc.symm.trans eq))
  apply (plan.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inr chk.1)),chk.2⟩)).weaken
  exact fun post => ⟨step.trans post.1,pre.sent post.2⟩

end Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
