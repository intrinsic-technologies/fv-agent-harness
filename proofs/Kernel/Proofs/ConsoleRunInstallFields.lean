import Kernel.Proofs.ConsoleRunFromCall
import Kernel.Proofs.KeyWipeBridgeCopy
import Kernel.Proofs.SlotModelKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c z b₀ : PlatformState} {k i s j : Nat} {o : StepObs} {up : Bool}

namespace Payload

theorem CopyCheck.key (h : CopyCheck w e sig k a c o) : KeyHandoff.CopyCheck w e sig k a c o :=
  h.elim KeyHandoff.CopyCheck.guard fun store => .inr (.inl store)

theorem InstallCheck.key (h : InstallCheck w e sig k a c o) :
    KeyHandoff.CopyCheck w e sig k a c o :=
  h.elim CopyCheck.key fun erase => .inr (.inr erase)

namespace AtScrub
variable (h : AtScrub w e sig b₀ s z i b up j c)
include h

theorem copy : Span e sig (PC.protect (KeyHandoff.CopyCheck w e sig)) s z j c := by
  refine Span.trans (j := i) (c := b) ?_ ?_
  · exact h.entry.map fun _ _ _ _ _ step => ⟨.inl step.1.1.1,step.1.2⟩
  · exact h.path.map fun _ _ _ _ _ step => ⟨step.1.1.1.key,step.1.2⟩

theorem run : KeyHandoff.HandoffRun e sig 2618 s z j c :=
  KeyHandoff.HandoffRun.copy h.copy h.timing (fun _ => h.done.clear)

theorem cpu : KeyHandoff.WipeCpu z.cpu c.cpu :=
  h.copy.fold (fun _ x => KeyHandoff.WipeCpu z.cpu x.cpu) (.refl _)
    fun _ _ _ _ prev _ chk => prev.trans chk.1.cpu.2

theorem fields : (UserState.System z.cpu → UserState.System c.cpu) ∧ SlotModel.DataKept z c := by
  have same := h.cpu
  exact ⟨same.system,same.ds,same.es,same.fs,same.gs,same.debugctl⟩

theorem journals (past : KeyHandoff.Journals e sig b₀ s) : KeyHandoff.Journals e sig b₀ j :=
  past.span h.start h.copy fun step _ => step.1.clean

theorem preUser (past : PreUser (traceWith e sig b₀) s) : PreUser (traceWith e sig b₀) j := by
  apply past.through
  intro k lo hi
  have step := (h.copy.traced h.start h.entryCovered).2.2 k lo hi
  rw [step.1.cpu.1]
  decide

end AtScrub
end Payload
end Kernel.Proofs.Direct.Console
