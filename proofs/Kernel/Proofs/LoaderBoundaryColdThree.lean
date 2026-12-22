import Kernel.Proofs.LoaderBoundaryColdMapping
import Kernel.Proofs.RoleLoaderJournalCommit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.ColdEvidence
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RoleLoader
open EntryRestore.Handoff (StringReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b model : PlatformState} {x y start : View}

theorem commitService (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (called : RoleValidation w .service x y)
    (mt : Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (controlled w e sig) i b
      (fun _ c => Arrival w e b (ServiceInstalled w x) c) := by
  refine append (loadRole he linked strings called mt fr) ?_
  intro k u t next ready mapped same frame
  have hw := next.cpu.world
  obtain ⟨_,proof⟩ := Journal.commit_role_kept (D := fun _ => False) hw mapped.mapped
    (RoleWrites.safe hw) (fun _ _ hp => ⟨.service,hp⟩)
  exact (publishService he next ready mapped proof same frame).plan

theorem installRole (r : Role) (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (d : RoleData w r.slot.val x.ram)
    (mt : Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.Plan e sig (controlled w e sig) i b
      (fun _ c => Arrival w e b (RoleInstalled w r x) c) := by
  refine append (mapRole r he linked strings pc sp d mt fr) ?_
  intro k u t next ready mapped same frame
  have hw := next.cpu.world
  obtain ⟨_,proof⟩ := Journal.commit_role (D := fun _ => False) hw mapped.mapped
    (RoleWrites.safe hw) (fun _ _ hp => ⟨r,hp⟩)
  exact (high he next ready proof same frame).plan

theorem throughRoles (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (launch : Launch w model start x) (dir : FsRun.WorkDir start.ram)
    (called : RoleValidation w .service x y)
    (mt : Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (controlled w e sig) i b
      (fun _ c => Arrival w e b (ServiceImage w model start) c) := by
  refine append (commitService he linked strings called mt fr) ?_
  intro k a s linkS strS installed mtS frS
  have svc := installed.service
  refine append (installRole .tools he linkS strS svc.pc svc.sp svc.data mtS frS) ?_
  intro l c t linkT strT tools mtT frT
  refine append (installRole .core he linkT strT tools.pc tools.sp tools.data mtT frT) ?_
  intro m d u linkC strC core mtC frC
  exact (low he linkC strC
    (Direction.console linkC.cpu.world launch dir installed tools core) mtC frC).plan

end Kernel.Proofs.Direct.LoaderBoundary.ColdEvidence
