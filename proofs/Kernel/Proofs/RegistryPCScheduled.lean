import Kernel.Proofs.RamfsScheduled
import Kernel.Proofs.EntryRestoreStringCold
import Kernel.Proofs.RegistryPCRamfs
import Kernel.Proofs.ColdGuardPagingNicPC
import Kernel.Proofs.RegistryPCCold

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k i : Nat}

theorem scheduledWithDirection (hb : Booted pin w e b) (sig : SignalSchedule)
    (run : ∀ {x : View}, Ramfs.Caller (bootSecretKeyLen w) x →
      Guard (Ramfs.cost (bootSecretKeyLen w)) x
        (LoaderBoundary.KeepsDirection x (Ramfs.Post (bootSecretKeyLen w) x))) :
    Resume.PlanCost e sig (RunGuardCold.Tracked w e sig) (Ramfs.total w) 0 b
      (fun i a => (∃ k, Ramfs.Returned w e sig b k i a) ∧
        Before (traceWith e sig b) i ∧ StringReady a) := by
  apply (Cold.pagingHistory hb sig).bind (m := Ramfs.cost (bootSecretKeyLen w))
  rintro k t ⟨⟨first,pg,_,_⟩,before⟩
  have eq := first.reached.actual
  subst t
  have q := pg.1.2.2.2
  have path := Cold.follow first hb (.refl _) (run (Ramfs.Caller.ofPaging hb q))
  apply (retain path before rfl first.reached.covered).weaken
  rintro j c ⟨⟨atC,lo,y,post,mt⟩,history⟩
  have out := post.1.actual mt
  have es := (StringReady.coldES hb atC.base).trans (StringReady.coldES hb first.base).symm
  have strings := StringReady.paging hb pg.1
  exact ⟨⟨k,first,pg,lo,atC,out,Ramfs.Ready.ofPaging hb q out⟩,history,
    strings.transfer es ((congrArg X86Proofs.dfBit mt.flags).trans post.2)⟩

end Kernel.Proofs.Registry.PC
