import Kernel.Proofs.ChildCreateParkSpec
import Kernel.Proofs.ProcessSwitchRestart
import Kernel.Proofs.FsRecoverySysCloseRetains
import Kernel.Proofs.ProcessRunTail

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees
open RunGuardCold (RejectedPick TrapFailure TrapReaped)
open SlotModel.ProcessRun (fdBytes)
open SlotModel.FsRecovery.Close (Retains)
open FsRun (RuntimeTables)

def Survives (x y : PlatformState) (p : Fin 16) : Prop :=
  Frame (fdBytes p) x.cpu.external y.cpu.external ∧ Retains x.cpu.external y.cpu.external

structure RejectionCells : Prop where
  saved : ∀ {w e sig b i ret k x m l y p},
    RejectedPick w e sig b i ret k x m l y → p ≠ i → Survives x y p
  trap : ∀ {w e sig b x i ret l f m g q d p},
    TrapFailure w e sig b x i ret l f m g → TrapReaped w e sig i m g q d →
    p ≠ i → Survives f d p

structure RejectKeeps (p : Fin 16) (P : PlatformState → Prop) : Prop where
  saved : ∀ {w e sig b i ret k x m l y},
    RejectedPick w e sig b i ret k x m l y → p ≠ i →
    RuntimeTables w x.cpu.external → RuntimeTables w y.cpu.external → P x → P y
  trap : ∀ {w e sig b x i ret l f m g q d},
    TrapFailure w e sig b x i ret l f m g → TrapReaped w e sig i m g q d →
    p ≠ i → RuntimeTables w f.cpu.external → RuntimeTables w d.cpu.external → P f → P d

end Kernel.Proofs.Direct.ChildCreate
