import Kernel.Proofs.ProcessLaunchCopyCold
import Kernel.Proofs.ProcessLaunchRole
import Kernel.Proofs.ProcessLaunchFrames
import Kernel.Proofs.NetRunRolePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch.Program
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RoleLoader Registry
open NetRun (BudgetBytes)
open NetRun.Loader (validateHeaders stackImage commit)
open LoaderBoundary (RoleValidation Linked RoleWrites ColdEvidence Arrival MappedImage ServiceImage)
open EntryRestore.Handoff (StringReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b model : PlatformState} {i : Nat} {r : Role} {x y t start : View}

structure Installed (w : InitialWorld) (r : Role) (x y : View) : Prop where
  kept : KeptImage y.ram r.slot (r.bytes w)
  role : RoleInstalled w r x y
  budget : Frame BudgetBytes x.ram y.ram
  image : ∃ t, MappedImage w r x t ∧ Frame (ProgramKeep r.slot) t.ram y.ram

theorem load (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (called : RoleValidation w r x y)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b (fun _ c =>
      Arrival w e b (fun u => MappedImage w r x u ∧ Frame BudgetBytes x.ram u.ram ∧
        KeptImage u.ram r.slot (r.bytes w)) c) := by
  have proof := validateHeaders linked.cpu.world called.1 called.2
  refine ColdEvidence.append (ColdEvidence.high he linked strings proof mt fr).plan ?_
  rintro k u l next ready ⟨ret,entry,headers,pre⟩ same frame
  obtain ⟨_,arg⟩ := ret.ready
  exact (ColdEvidence.high he next ready
    (stackImage next.cpu.world ret entry headers pre
      (fun _ _ _ head prep => ProcRecovery.Cold.High.Load.copySegmentExact next.cpu.world arg.caller head prep)) same frame).plan

theorem install (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (called : RoleValidation w r x y)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (Installed w r x) c) := by
  refine ColdEvidence.append (load he linked strings called mt fr) ?_
  rintro k u t next ready ⟨mapped,pre,image⟩ same frame
  obtain ⟨n,proof⟩ := commit next.cpu.world mapped.mapped
  have run := Journal.follow_commit (k := k) (sig := sig) (i := r.slot)
    (Q := fun z => RoleInstalled w r x z ∧ Frame BudgetBytes t.ram z.ram)
    he next proof same frame (RoleWrites.safe next.cpu.world)
  apply (ColdEvidence.finish ready same run).plan.weaken
  intro j c arrived
  apply arrived.weaken
  rintro z ⟨⟨role,f⟩,program⟩
  exact ⟨image.frame program,role,pre.trans f,t,mapped,program⟩

theorem beginRole (r : Role) (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (d : RoleData w r.slot.val x.ram)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (Installed w r x) c) := by
  have proof := LoaderBoundary.Direction.prepare_role r pc sp d
  refine ColdEvidence.append (ColdEvidence.low he linked strings proof mt fr).plan ?_
  exact fun next ready called same frame =>
    install (r := r) (x := x) he next ready called same frame

def Image (w : InitialWorld) (model : PlatformState) (start t : View) : Prop :=
  ServiceImage w model start t ∧ Images w t.ram

theorem console (hw : valid w) (entered : LoaderBoundary.Launch w model start x)
    (dir : FsRun.WorkDir start.ram) (service : Installed w .service x y)
    (tools : Installed w .tools y t) {u : View} (core : Installed w .core t u) :
    LoaderBoundary.Direction.LowGuard 2814 u (Image w model start) := by
  have h := three_roles service.role tools.role core.role
  apply LoaderBoundary.Direction.LowGuard.ofDirect
  apply (Journal.console_kept h (entered.workDir dir)).weaken
  rintro z ⟨ready,q,d,b⟩
  obtain ⟨a,⟨l,validated,entry,kept⟩,keep⟩ := service.image
  obtain ⟨after,stack,out,post,fetch⟩ := from_elf hw kept keep tools.role core.role d b
  exact ⟨⟨x,entered,ready,l,after,stack,validated,entry,out,post,fetch⟩,
    allImages service.kept tools.role tools.kept core.role core.kept d b⟩

theorem throughRoles (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (entered : LoaderBoundary.Launch w model start x)
    (dir : FsRun.WorkDir start.ram) (called : RoleValidation w .service x y)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) i b
      (fun _ c => Arrival w e b (Image w model start) c) := by
  refine ColdEvidence.append (install he linked strings called mt fr) ?_
  intro k a s linkS strS svc mtS frS
  refine ColdEvidence.append (beginRole .tools he linkS strS svc.role.pc
    svc.role.sp svc.role.data mtS frS) ?_
  intro l c t linkT strT tools mtT frT
  refine ColdEvidence.append (beginRole .core he linkT strT tools.role.pc
    tools.role.sp tools.role.data mtT frT) ?_
  intro m d u linkC strC core mtC frC
  exact (ColdEvidence.low he linkC strC
    (console linkC.cpu.world entered dir svc tools core) mtC frC).plan

end Kernel.Proofs.Direct.ProcessLaunch.Program
