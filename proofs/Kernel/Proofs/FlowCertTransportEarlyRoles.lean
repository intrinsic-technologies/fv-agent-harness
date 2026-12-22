import Kernel.Proofs.FlowCertTransportEarlyPipes

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Image
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RoleLoader Registry NetRun.Loader
open LoaderBoundary (RoleValidation Linked RoleWrites ColdEvidence Arrival MappedImage ServiceImage)
open EntryRestore.Handoff (StringReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b model : PlatformState} {i : Nat} {r : Role} {x y t start : View}

theorem console (hw : valid w) (entered : LoaderBoundary.Launch w model start x)
    (dir : FsRun.WorkDir start.ram) (service : Installed w .service x y)
    (tools : Installed w .tools y t) {u : View} (core : Installed w .core t u) :
    Cold.LowGuard 2814 u (Loader.Image w model start) := by
  have h := three_roles service.role tools.role core.role
  apply Cold.LowGuard.ofDirect
  apply (Local.Kernel.Proofs.Direct.RoleLoader.Journal.console_kept h (entered.workDir dir)).weaken
  rintro z ⟨ready,q,d,b⟩
  obtain ⟨a,⟨l,validated,entry,kept⟩,keep⟩ := service.image
  obtain ⟨after,stack,out,post,fetch⟩ := from_elf hw kept keep tools.role core.role d b
  have roles := (service.budget.trans tools.budget).trans core.budget
  exact ⟨⟨x,entered,ready,l,after,stack,validated,entry,out,post,fetch⟩,
    ((launch entered).trans roles).trans (directory d b)⟩

theorem throughRoles (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (entered : LoaderBoundary.Launch w model start x)
    (dir : FsRun.WorkDir start.ram) (called : RoleValidation w .service x y)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (SafeKept (ColdEvidence.controlled w e sig)) i b
      (fun _ c => Arrival w e b (Loader.Image w model start) c) := by
  refine Cold.appendSafe (install he linked strings called mt fr) ?_
  intro k a s linkS strS svc mtS frS
  refine Cold.appendSafe (beginRole .tools he linkS strS svc.role.pc
    svc.role.sp svc.role.data mtS frS) ?_
  intro l c t linkT strT tools mtT frT
  refine Cold.appendSafe (beginRole .core he linkT strT tools.role.pc
    tools.role.sp tools.role.data mtT frT) ?_
  intro m d u linkC strC core mtC frC
  exact (Cold.lowSafe he linkC strC
    (console linkC.cpu.world entered dir svc tools core) mtC frC).plan

end Kernel.Proofs.Direct.NetRun.Early.Image
