import Kernel.Proofs.DwordCompareWriteStage
import Kernel.Proofs.DwordCompareWriteRamfs
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.ColdGuardRngWriteLayout
import Kernel.Proofs.HighCopyPool

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (TableBytes RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {s ret : Addr} {x y z : View}
  {m n : Ram} {k : Fin 128} {p : Addr}

def seekCost (m : Ram) (k : Fin 128) := if appendFlag m k = 0 then 2 else 6
def filePos (m : Ram) (k : Fin 128) :=
  if appendFlag m k = 0 then position m k else sizeNow m k

theorem positionSeek (fr : Frame belowBuffer m n) (bound : (ofObj m k.val).toNat < 256) :
    position (seekRam n k) k = filePos m k := by
  have flag : appendFlag n k = appendFlag m k :=
    congrArg (fun v : BitVec 8 => v &&& 4) (rowFrame fr k 13 8 (by decide))
  have obj : ofObj n k.val = ofObj m k.val := rowFrame fr k 8 32 (by decide)
  unfold seekRam filePos
  rw [flag]
  split
  · exact rowFrame fr k 16 64 (by decide)
  rw [positionSet,sizeNow,sizeNow,obj]
  have := inodeAddr_bounds bound
  apply fr.load
  exact Inside.plus (k := 8) (by omega) (by omega) (fun _ _ _ => by unfold belowBuffer; omega)

def outsideOffset (k : Fin 128) (p : Addr) := ¬ Window ((ofileAddr k.val).toNat+16) 8 p

theorem outsideOffset.tables (k : Fin 128) (hp : TableBytes p) : outsideOffset k p := by
  have addr : (ofileAddr k.val).toNat = 0x211d60 + 24*k.val := by
    unfold ofileAddr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold outsideOffset Window
  rw [addr]
  rcases hp with (hp|hp) | ⟨i,hp⟩ | ⟨j,hp⟩ | ⟨q,hp⟩
  all_goals first | omega | (unfold Window at hp; omega)

def fileFrame (x : View) (s : Addr) (k : Fin 128) (p : Addr) :=
  buffered x s p ∧ outsideOffset k p

theorem fileFrame.tables (area : CopyArea s) (inv : RuntimeTables w x.ram)
    (fr : Frame (fileFrame x s k) x.ram n)
    (present : ∀ p, (peek x.ram p).isSome → (peek n p).isSome) : RuntimeTables w n := by
  apply inv.fields _ (fun p _ _ => present p)
  apply fr.mono
  exact fun p hp => ⟨area.meta x (Direct.FsRun.TableBytes.records hp).2,outsideOffset.tables k hp⟩

theorem fileFrame.layout (area : CopyArea s) (word : ColdGuardWrite.LayoutWord x.ram)
    (fr : Frame (fileFrame x s k) x.ram n) : ColdGuardWrite.LayoutWord n := by
  refine word.frame (fr.mono ?_)
  intro p hp
  have := ofileAddr_bounds k.isLt
  unfold Window at hp
  exact ⟨area.meta x (by unfold belowBuffer; omega),by unfold outsideOffset Window; omega⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
