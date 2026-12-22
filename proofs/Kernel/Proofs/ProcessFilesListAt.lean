import Kernel.Proofs.ProcessFilesListSteps
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.PrepMapSeekChoice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun.FamilyFiles (DentsVisit)
open SlotModel.DwordCompare.Write (position)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open RunGuardCold.Fresh (Replied)
set_option autoImplicit false

structure Listing.Change (m n : Ram) : Prop where
  tables : Frame FsRun.TableBytes m n
  regular : ∀ k : Fin 128, ofKind m k.val = 1 → position n k = position m k

def ListAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ t ∧
    Listing.Change (traceWith e sig b j).cpu.external c.cpu.external ∧
    ∃ l h, Arrived w e sig b j i ip 11 l h ∧ Span e sig (DentsVisit w e sig b) l h t c

end Kernel.Proofs.Direct.ProcessFiles
