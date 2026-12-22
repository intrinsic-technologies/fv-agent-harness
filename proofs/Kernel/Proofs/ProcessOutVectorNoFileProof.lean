import Kernel.Proofs.ProcessOutVectorNoFile
import Kernel.Proofs.ProcessOutVectorMoves
import Kernel.Proofs.ProcessFilesSeekPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

private def nonRegular : VectorPolicy where
  eligible := NoFile
  channels := fun h same => h.channels same
  check := NoFileCheck
  step := fun hit fr pool =>
    ⟨⟨hit,.of_agree (ProcessFiles.metaTable fr)⟩,
      hit.1.1.1.priv.1,fr.mono fun _ hp => .inl hp,pool⟩
  keep := fun _ => True
  frame := fun _ _ => trivial

theorem vectorNoFilePlan (calls : NoFilePlan) : VectorNoFilePlan := by
  have scalar : nonRegular.Scalar := by
    intro w e sig a i s ret k C he hw Ci src targets ready seg kc
    obtain ⟨n,pos,path⟩ := calls (C := C) (sig := sig) (k := k) he hw Ci src targets ready seg kc
    exact ⟨n,pos,⟨path.weaken fun h => ⟨h.1,id⟩⟩⟩
  have go : nonRegular.Vector := SlotModel.VectorIO.Writev.Outside.replay scalar
  intro w e sig a i t ret j C he h env deep Ci targets ready seg fs io kc
  obtain ⟨n,pos,p⟩ := go (C := C) (sig := sig) (j := j) he h env deep Ci targets ready seg fs io kc
  exact ⟨n,pos,p.path.weaken fun r => r.1⟩

end Kernel.Proofs.Direct.ProcessOutside
