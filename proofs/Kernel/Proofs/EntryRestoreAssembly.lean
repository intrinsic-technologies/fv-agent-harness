import Kernel.Proofs.Assembly
import Kernel.Proofs.EntryRestoreHandoffJournal
import Kernel.Proofs.LoaderBoundaryFramed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry Rep

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs}

theorem Rep.Wipe.Checked.tick {job : Wipe} (h : Wipe.Checked w e sig job k a c o) :
    Assembly.Tick w e sig b k a c o :=
  ⟨h.ring,h.control,h.runEdge,h.modelReplay,.inl h.tracked.uart⟩

namespace Handoff

theorem EntryCheck.tick (h : EntryCheck w e sig k a c o) :
    Assembly.Tick w e sig b k a c o :=
  ⟨h.ring,h.control,.live h.tracked,h.modelReplay,.inl h.tracked.uart⟩

theorem FramedEntry.tick (h : FramedEntry w e sig k a c o) :
    Assembly.Tick w e sig b k a c o :=
  h.1.1.1.tick

theorem enterTicks {x : View} {start : PlatformState} (hb : Booted pin w e b)
    (arr : LoaderBoundary.Arrival w e start (fun y =>
      RoleLoader.Handoff x y ∧ ServiceInput y.ram ∧
        Wipe.page.backed y.ram ∧ Wipe.boot.backed y.ram) a) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 516 k a (fun j d =>
      Span e sig (FramedEntry w e sig) k a j d ∧ Entered w e sig k a j d ∧
        ServiceInput d.cpu.external ∧ d.cpu.GPR[5] = x.regs[5]) := by
  have path := enterFramed (sig := sig) (i := k) hb.2.1 arr.2 arr.1
  apply (path.history.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ h => h.tick)).weaken
  exact fun out => ⟨out.1,out.2.2⟩

end Handoff

end Kernel.Proofs.Direct.EntryRestore
