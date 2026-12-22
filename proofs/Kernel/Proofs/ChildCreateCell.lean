import Kernel.Proofs.ChildCreateSpec
import Kernel.Proofs.ProcessFilesForkFields

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView (link)
open Direct.FsRun (Balanced TableBytes number)
open ProcessFiles (OpenFields openFieldsAt)

variable {x : PlatformState} {m n : Ram} {p i : Fin 16} {d f : Fin 32}
  {row : Fin 16} {write : Bool} {fd : Nat}

def Cell (m : Ram) (p : Fin 16) (f : Fin 32) (row : Fin 16) (write : Bool) : Prop :=
  ∃ o : Fin 128, number m p f = o.val + 1 ∧
    (ramReadU32 m (Transport.openFileAddr link o.val + 4)).toNat = (if write then 4 else 3) ∧
    (ramReadU32 m (Transport.openFileAddr link o.val + 8)).toNat = row.val

theorem Binding.cell (h : Binding x p fd row write) :
    ∃ f : Fin 32, f.val = fd ∧ Cell x.cpu.external p f row write := by
  obtain ⟨f,o,eq,⟨idx,_⟩,kind,obj⟩ := h
  exact ⟨f,eq,o,idx,kind,obj⟩

theorem Binding.slot (h : Binding x p f.val row write) : Cell x.cpu.external p f row write := by
  obtain ⟨d,idx,cell⟩ := h.cell
  have same : d = f := Fin.ext idx
  exact same ▸ cell

theorem Cell.binding (bal : Balanced x.cpu.external) (h : Cell x.cpu.external p f row write) :
    Binding x p f.val row write := by
  obtain ⟨o,num,kind,obj⟩ := h
  exact ⟨f,o,rfl,⟨num,bal.holds p f o num⟩,kind,obj⟩

theorem Cell.nonzero (h : Cell m p f row write) : number m p f ≠ 0 := by
  obtain ⟨o,num,_⟩ := h
  rw [num]
  exact Nat.succ_ne_zero _

theorem cell_iff (slot : number n i d = number m p f)
    (fr : Frame OpenFields m n) :
    Cell n i d row write ↔ Cell m p f row write := by
  unfold Cell
  apply exists_congr
  intro o
  rw [slot,openFieldsAt fr o 4 (by decide),openFieldsAt fr o 8 (by decide)]

theorem table_number (h : Frame TableBytes m n) (p : Fin 16) (f : Fin 32) :
    number n p f = number m p f := by
  have eq := LoaderSpan.word32 h _ (TableBytes.fd p f).byte
  rw [number,number,FsRun.fd_low,eq,← FsRun.fd_low]

theorem table_cell (h : Frame TableBytes m n) :
    Cell n p f row write ↔ Cell m p f row write :=
  cell_iff (table_number h p f) (h.mono fun _ hp => OpenFields.table hp)

end Kernel.Proofs.Direct.ChildCreate
