import Kernel.Proofs.ProcessSetupScalarSpec
import Kernel.Proofs.NicAdminMacWritePost
import Kernel.Proofs.FsRecoveryPut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open SlotModel.FsRecovery.Close (PutEffect Room tag)
set_option autoImplicit false

def NoRegular (m : Ram) (i : Fin 16) : Prop :=
  ∀ d (j : Fin 128), slotNumber m i d = j.val + 1 →
    ofKind m j.val = 3 ∨ ofKind m j.val = 4

structure ScalarFrames : Prop where
  noRegular : ∀ {w e sig b k j l}, ServiceAt w e sig b k j l → ∀ i,
    NoRegular (traceWith e sig b j).cpu.external i
  channels : ∀ {m n i}, NoRegular m i → FsRun.SameChannels m n → NoRegular n i
  putMetadata : ∀ {m s bp bx j words n}, PutEffect m s bp bx j words n → Room s 40 →
    (tag m j = 3 ∨ tag m j = 4) → Frame FsRun.Metadata m n

end Kernel.Proofs.Direct.ProcessSetup
