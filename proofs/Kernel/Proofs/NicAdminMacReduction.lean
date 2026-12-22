import Kernel.Proofs.NicAdminMacSelectedPrefix
import Kernel.Proofs.NicAdminMacBacking
import Kernel.Proofs.PortCodecMacCommands

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {n : Nat}

theorem bootEvidence (hb : Booted pin w e b) (sig : SignalSchedule) :
    BootEvidence w e sig b :=
  PortCodec.commandJournal.boot hb sig

theorem preUser (hb : Booted pin w e b) (prior : ∀ t < n, (traceWith e sig b t).cpu.CPL ≠ 3) :
    MacLog.At w e sig b n ∧ RunIngress.PrivateBacked (traceWith e sig b n).cpu.external := by
  have boot := bootEvidence hb sig
  refine ⟨boot.history hb prior, boot.privateBacked hb ?_⟩
  rintro t lt ⟨i,le,first,_⟩
  exact prior i (Nat.lt_of_le_of_lt le lt) first.1

theorem firstBacked (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    RunIngress.PrivateBacked (traceWith e sig b n).cpu.external :=
  (preUser hb first.2).2

theorem Remaining.macAdoption (tail : Remaining) : Kernel.Proofs.Checked.selectedMacAdoption :=
  tail.adoption PortCodec.commandJournal

end Kernel.Proofs.Direct.NicAdmin.Mac
