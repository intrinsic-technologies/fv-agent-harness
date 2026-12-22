import Kernel.Proofs.FamilyFilesDentsTransfer
import Kernel.Proofs.ProcessRingsRows

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen LeafCert)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (BodyKeep)
open Kernel.Proofs.Direct.FsRun (Records TableBytes Metadata)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def DentsProtected (p : Addr) := ((Inputs p ∧ BodyKeep p) ∨ BootRows p) ∨ TableBytes p

abbrev DentsCert := LeafCert DentsProtected

variable {p : Addr} {n : BitVec 16} {m r : Ram}

theorem DentsProtected.input (h : DentsProtected p) : Inputs p := by
  rcases h with (⟨inp,_⟩ | row) | table
  · exact inp
  · have := row.bounds
    exact (show Records p from ⟨by omega,by omega⟩).input
  · exact table.records.input

theorem DentsProtected.before (h : DentsProtected p) : dentsKeep p := by
  refine ⟨h.input,?_⟩
  unfold Scratch Window
  rcases h with (⟨_,body⟩ | row) | tab
  · unfold BodyKeep BootPT.area at body
    omega
  · have := row.bounds
    omega
  · have recs := tab.records
    unfold Records at recs
    omega

theorem dentsOffsetAway (valid : Fcntl.Valid n)
    (win : Window (ofilePointer n + 16).toNat 8 p) : ¬ Widen DentsProtected p := by
  have hi := valid.2
  rw [ofile16Nat valid] at win
  unfold Window at win
  rintro (old|passive)
  · rcases old with (⟨_,body⟩ | row) | (md | ⟨i,fd⟩ | ⟨k,file⟩ | ⟨q,pipe⟩)
    · unfold BodyKeep BootPT.area at body
      omega
    · have := row.bounds
      omega
    · unfold Metadata Window at md
      omega
    · have := i.isLt
      unfold Window at fd
      omega
    · unfold Window at file
      omega
    · unfold Window at pipe
      omega
  · have := passive.bounds
    omega

theorem dentsOffsetStore (valid : Fcntl.Valid n) (v : Addr) :
    Avoids (Widen DentsProtected) (Write.store (ofilePointer n + 16) v).journal := by
  have pos := ofile16Nat valid
  have hi := valid.2
  refine .store (.store ?_ ?_) (fun _ win => dentsOffsetAway valid win) (by omega)
  all_goals
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega

theorem dentsOffsetArea (valid : Fcntl.Valid n) : Inside Workspace (ofilePointer n + 16) 8 := by
  have pos := ofile16Nat valid
  have hi := valid.2
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem dentsOffsetPast (valid : Fcntl.Valid n) (v : Addr)
    (a : Addr) (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    memLoad (memStore m (ofilePointer n + 16) v) a 64 = memLoad m a 64 := by
  have pos := ofile16Nat valid
  have top := valid.2
  exact read_past _ _ _ _ _ (by unfold Separate; omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
