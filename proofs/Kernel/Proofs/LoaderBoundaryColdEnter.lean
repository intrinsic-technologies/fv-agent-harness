import Kernel.Proofs.EntryRestoreHandoffEnter
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.RegistryConsole

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry EntryRestore
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c d : PlatformState} {i j : Nat}

theorem handoffFrame (h : Handoff.Entered w e sig i c j d) :
    Frame (consoleKeep w) c.cpu.external d.cpu.external := by
  apply h.frame.mono
  rintro p ⟨stable,off,_,stack⟩
  refine ⟨off,?_,stable⟩
  unfold Window at stack ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem handoffTables (h : FsRun.RuntimeTables w c.cpu.external)
    (hw : valid w) (fr : Frame (consoleKeep w) c.cpu.external d.cpu.external) :
    FsRun.RuntimeTables w d.cpu.external := by
  apply h.frame
  apply fr.mono
  intro p hp
  refine ⟨Direct.Inputs.stable hw hp.input,?_,?_,?_⟩
  · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    unfold FsRun.Records at hp
    omega
  all_goals unfold Window; unfold FsRun.Records at hp; omega

end Kernel.Proofs.Direct.LoaderBoundary
