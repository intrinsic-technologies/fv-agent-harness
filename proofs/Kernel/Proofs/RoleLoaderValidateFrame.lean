import Kernel.Proofs.FamilyExecPreHandoff
import Kernel.Proofs.ProcRecoveryValidateFinish

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86.Machine X86Proofs
set_option autoImplicit false

def ExecKeep (p : Addr) : Prop :=
  ¬ SlotModel.ProcessRun.ExecPre.ExecPreScratch p ∨ Window 0x123fec0 24 p ∨ Window 0x210b10 0x1110 p

theorem keep_execKeep {p : Addr} (h : ExecKeep p) : keep 0x123fe00 0x123fea8 p := by
  unfold keep outside ProcRecovery.scratch
  unfold ExecKeep SlotModel.ProcessRun.ExecPre.ExecPreScratch at h
  unfold Window at *
  simp only [BitVec.reduceToNat] at *
  omega

theorem Frame.execKeep {m t : Ram} (fr : Frame (keep 0x123fe00 0x123fea8) m t) : Frame ExecKeep m t :=
  fr.mono fun _ hp => keep_execKeep hp

end Kernel.Proofs.Direct.ProcRecovery.Validate
