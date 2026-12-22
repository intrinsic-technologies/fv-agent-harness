import Kernel.Proofs.RoleLoaderJournalConsole
import Kernel.Proofs.RoleLoaderFromElf
import Kernel.Proofs.LoaderBoundaryColdImage
import Kernel.Proofs.LoaderBoundaryColdPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RoleLoader ProcRecovery
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000

structure ServiceInstalled (w : InitialWorld) (x y : View) : Prop where
  service : RoleInstalled w .service x y
  image : ∃ l a, RetainedElf w .service x l ∧ Load.Entry l.ram 0x123ff50 ∧
    Load.KeptRole w .service x l a ∧ Frame (ProgramKeep 0) a.ram y.ram

variable {w : InitialWorld} {model : PlatformState} {start x y z u : View}

theorem Direction.console (hw : valid w) (launch : Launch w model start x)
    (dir : FsRun.WorkDir start.ram) (service : ServiceInstalled w x y)
    (tools : RoleInstalled w .tools y z) (core : RoleInstalled w .core z u) :
    Direction.LowGuard 2814 u (ServiceImage w model start) := by
  have h := three_roles service.service tools core
  apply Direction.LowGuard.ofDirect
  apply (Journal.console_kept h (launch.workDir dir)).weaken
  rintro t ⟨ready,q,d,b⟩
  obtain ⟨l,a,validated,entry,kept,keep⟩ := service.image
  obtain ⟨after,stack,out,post,fetch⟩ := from_elf hw kept keep tools core d b
  exact ⟨x,launch,ready,l,after,stack,validated,entry,out,post,fetch⟩

end Kernel.Proofs.Direct.LoaderBoundary
