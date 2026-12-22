import Kernel.Proofs.ProcessSetupMkdir
import Kernel.Proofs.ProcessSetupMkdirEntry
import Kernel.Proofs.ProcessSetupMkdirPlan
import Kernel.Proofs.ProcessSetupMkdirRoom
import Kernel.Proofs.ProcessFilesMkdirSetup
import Kernel.Proofs.ProcessFilesPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {ip : Addr}

theorem resolver (ent : PhysicalEntry LiveQueueVisits w e sig b j 1)
    (issued : IssuedCall w e sig b j 1 n ip)
    (arg : (traceWith e sig b j).cpu.GPR[7] = 0x10002c0d0)
    (bytes : Source (traceWith e sig b j).cpu.external)
    (ready : SetupReady (traceWith e sig b j)) :
    ProcessFiles.ResolveWith (ProcessFiles.Setup 1) w e sig b j 1 ip := by
  intro l h arrived k a x call mt steps handler inputs ks hm
  obtain ⟨path,src,facts⟩ := resolverInputs ent issued arg bytes ready arrived call mt steps
  obtain ⟨cost,plan⟩ := SlotModel.FsRun.Resolve.Installer.resolvePlan (k := k)
    call mt handler inputs ks hm path src facts
  refine ⟨cost,CopyGuard.Caller.PlanCost.weaken plan ?_⟩
  rintro t c ⟨res,z,post,same⟩
  exact ⟨res,z,post.1,same,post.2.1,fun _ => room call mt facts post⟩

theorem firstMkdir : FirstMkdir := by
  intro w e sig b k j t hb _ cov _ call nr arg _ bytes ready app
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  rw [pre] at nr arg bytes ready
  have cap : Transport.procField ProcessView.link (traceWith e sig b j) 1
      ProcessView.link.procFsCapOff ≠ 0 := by rw [ready.fsCap]; decide
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := ProcessFiles.mkdirResultWith ent issued
    (congrArg BitVec.toNat nr) cap (resolver ent issued arg bytes ready) app.order (.inr seen)
  have same := ProcessFiles.unique (ProcessFiles.physicalApplied sim (cov.mono le) applied) app
  subst m
  rw [sim.state cov]
  exact ans.setup

end Kernel.Proofs.Direct.ProcessSetup
