import Kernel.Proofs.PrepJoinExecution
import Kernel.Proofs.PrepJoinPair
import Kernel.Proofs.AssemblyDriver
import Kernel.Proofs.BootPairJoins

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.GrubBoot
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e tail : PlatformEnv} {s : GrubBoot.State}
  {hw : Hardware} {l : Loader} {cpu : RamState} {sig : SignalSchedule}
  {start model x y : PlatformState} {k n : Nat}

theorem preparationOfReplay
    (replay : ∀ {w s source tail start model}, Booted pin w tail model →
      BootPair.Rules w s source tail start model) : Kernel.Proofs.Checked.GrubBoot.Preparation pin := by
  apply PrepPlan.preparationOfStages
  intro w e l hw cpu i
  refine Stage.stages ((PrepJoin.run i).weaken ?_)
  intro t done
  refine ⟨?_,done.terminal.2⟩
  rcases done with h | ⟨halt,_⟩
  · obtain ⟨tail,model,dev,suffix,hb,device,rel⟩ := h.boot i
    obtain ⟨pc,bars,command⟩ := h.configured
    exact .inl ⟨pc,h.supported,h.placed.scrubbed i.loader,
      BootPair.joins pc bars command suffix hb device rel (replay hb)⟩
  · exact halt

theorem preparationOfDriver {S : Invariant} (driver : Assembly.Driver S) :
    Kernel.Proofs.Checked.GrubBoot.Preparation pin := by
  apply preparationOfReplay
  intro w s source tail start model hb
  exact driver.replay hb

end Kernel.Proofs.Direct.PrepJoin
