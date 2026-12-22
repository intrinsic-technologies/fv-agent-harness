import Kernel.Proofs.NicBarEarlyPaging
import Kernel.Proofs.RegistryPCStrings

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Ramfs.run

end Kernel.Proofs.Direct.NetRun.Early

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct.EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

theorem ramfs (hb : Booted pin w e b) (sig : SignalSchedule) :
    Resume.PlanCost e sig (Step w e sig) (Ramfs.total w) 0 b
      (fun i a => (∃ k, Ramfs.Returned w e sig b k i a) ∧ StringReady a) := by
  apply (paging hb sig).bind (m := Ramfs.cost (bootSecretKeyLen w))
  rintro k t ⟨first,pg,_,_⟩
  have eq := first.reached.actual
  subst t
  have q := pg.1.2.2.2
  have path := follow first hb (.refl _)
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Ramfs.run (Ramfs.Caller.ofPaging hb q)).direction
  apply path.weaken
  rintro j c ⟨atC,lo,y,post,mt⟩
  have out := post.1.actual mt
  have es := (StringReady.coldES hb atC.base).trans (StringReady.coldES hb first.base).symm
  have strings := StringReady.paging hb pg.1
  exact ⟨⟨k,first,pg,lo,atC,out,Ramfs.Ready.ofPaging hb q out⟩,
    strings.transfer es ((congrArg X86Proofs.dfBit mt.flags).trans post.2)⟩

end Kernel.Proofs.Direct.NetRun.Early
