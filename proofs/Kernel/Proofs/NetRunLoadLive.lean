import Kernel.Proofs.NetRunLoadReplay
import Kernel.Proofs.RunServiceRuntime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace NicAdmin
structure LoadWitness (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc : Addr) (op : Form) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  site : LoadSite pc op
  ip : b.cpu.RIP = pc
  before : HighCert.Ready w e b
  guard : op.guard (view b)
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  edge : Edge e sig i b c o
  tracked : Live.Tracked w e sig i b c o
  result : Matches ((op.eval (view b) (reading e sig op i b)).apply (view b)) (view c)
  issued : ∃ t, Direct.NicAdmin.LoadIssue e (raiseSignal (sig i) b) t
      (op.eval (view b) (reading e sig op i b)) ∧
    Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o
  segments : Segments b
end NicAdmin

slot_rule NicAdmin.LoadWitness.stores
slot_rule NicAdmin.LoadWitness.retired

namespace NicAdmin
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {o : StepObs} {i : Nat} {pc : Addr} {op : Form}

namespace LoadWitness
variable (h : LoadWitness w e sig pc op i b c o)
include h

theorem after : HighCert.Ready w e c ∧ Segments c ∧ Kept b c := by
  obtain ⟨_,issue,svc⟩ := h.issued
  obtain ⟨post,seg,kept⟩ := loadReady issue (h.before.raise _) (h.segments.raise _) svc
  exact ⟨post,seg,(Kept.raise b _).trans kept⟩

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) := by
  obtain ⟨_,issue,_⟩ := h.issued
  exact MacLog.Replays.unchanged issue.step issue.bus

theorem preserves : RunService.Preserves e sig i b c o :=
  .ofFrame h.tracked.quiet.2.2 h.retired (.refl _) (.refl _) (fun _ => .refl _)

end LoadWitness

end NicAdmin
end Kernel.Proofs.Direct.SlotModel
