import Kernel.Proofs.ProcessRegularObject
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.RegistryFileTables

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem regularObjectOfTables {m : Ram} (fd : FdTables m)
    (o : Fin 128) (kind : ofKind m o.val = 1) : 4 ≤ (ofObj m o.val).toNat := by
  have tag : (openFile m o).kind = 1 := by
    rw [Registry.file_kind]
    exact congrArg BitVec.toNat kind
  apply Nat.le_of_not_lt
  intro low
  have excluded : ExcludedIndex (ofObj m o.val).toNat := by
    unfold ExcludedIndex
    omega
  exact fd.fileExclusion _ excluded o tag (Registry.file_obj m o)

variable [Kernel.Proofs.NetworkConfig]

theorem regularObjectAtUser {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} : RegularObjectAtUser w e sig b := by
  refine fun {j} hb cov user o kind => ?_
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  rw [sim.state cov] at user kind ⊢
  rcases (ProcessBoundary.family.work.physical.user hb (sim.covered.mp cov) user).hit with
    ⟨_,_,src⟩ | ⟨priv,_,_⟩
  · exact regularObjectOfTables src.resources.tables.files o kind
  · exact absurd (priv.symm.trans user) (by decide)

theorem regularObjectAtEntry : RegularObjectAtEntry := by
  intro w e sig b j i ent
  exact regularObjectOfTables ent.src.resources.tables.files

theorem regularObjectAtPark : RegularObjectAtPark := by
  intro w e sig b u ret idle first n flag k x j a handler
  exact regularObjectOfTables handler.facts.resources.tables.files

theorem regularObjects : RegularObjects where
  user := by intro w e sig b; exact regularObjectAtUser
  entry := regularObjectAtEntry
  park := regularObjectAtPark

end Kernel.Proofs.Direct.ProcessFiles
