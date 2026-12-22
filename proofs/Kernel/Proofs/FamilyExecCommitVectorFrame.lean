import Kernel.Proofs.FamilyExecCommitVectorSites
import Kernel.Proofs.FamilyExecCommitStack

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Registry.PC
open Direct.NetRun.DenialVisit (Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {p : Addr} {m u : Ram} {k : Nat}

theorem execVectorOutside (hp : ExecStackLocal p) (lo : 0x211c20 ≤ p.toNat)
    (hi : p.toNat < 0x211d60) : False := by
  rcases hp with ((header | files | args | reply | stack) | info) | pages
  · rcases header with h | ⟨i,h⟩ | driver
    · unfold Window at h; omega
    · unfold Window at h; omega
    · have := driver.range; omega
  · rcases files with (h | h) | ⟨i,h⟩ | ⟨j,h⟩ | ⟨q,h⟩
    all_goals first | omega | (unfold Window at h; omega)
  · unfold ExecCommitBytes Direct.ProcRecovery.scratch Window at args; omega
  · unfold ExecReplyBytes Window at reply; omega
  · unfold Window at stack; omega
  · unfold Window at info; omega
  · unfold BootPT.area at pages; omega

def ExecVectorCell (p : Addr) : Prop := 0x211c20 ≤ p.toNat ∧ p.toNat + 8 ≤ 0x211d60

theorem ExecVectorCell.inside (h : ExecVectorCell p) : Inside SlotModel.Workspace p 8 := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨by omega,by omega,fun _ a b => .inl ⟨by omega,by omega⟩⟩

theorem ExecVectorCell.avoid (h : ExecVectorCell p) (v : Addr) :
    Avoids (Widen Journal.kept) (Write.store p v).journal := by
  obtain ⟨lo,hi⟩ := h
  refine Avoids.store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · intro q hq hit
    unfold Window at hq
    exact execBufferFree (p := q) (by omega) (by omega) (.inl (.inl hit))

theorem ExecVectorCell.store (h : ExecVectorCell p) (v : Addr) (fr : Frame ExecStackLocal m u) :
    Frame ExecStackLocal m (memStore u p v) := by
  obtain ⟨lo,hi⟩ := h
  refine Frame.afterWrite _ _ _ fr (by omega) ?_
  intro q hq a b
  exact execVectorOutside hq (by omega) (by omega)

theorem execOffsetRead (h : k < 32) : Inside Direct.Inputs (bump (8*k) + 0x211b20) 8 := by
  rw [BitVec.add_comm]
  have pos : (0x211b20 + bump (8*k)).toNat = 0x211b20 + 8*k :=
    addr_sum 0x211b20 (8*k) (by simp; omega)
  refine ⟨by omega,by omega,?_⟩
  intro q lo hi
  exact .inl (.inl ⟨by omega,by omega⟩)

theorem execArgCell (h : k < 32) : ExecVectorCell (bump (8*k) + 0x211c28) := by
  rw [BitVec.add_comm]
  have pos : (0x211c28 + bump (8*k)).toNat = 0x211c28 + 8*k :=
    addr_sum 0x211c28 (8*k) (by simp; omega)
  unfold ExecVectorCell
  omega

theorem execVectorCell (h : k < 40) : ExecVectorCell (bump (8*k) + 0x211c20) := by
  rw [BitVec.add_comm]
  have pos : (0x211c20 + bump (8*k)).toNat = 0x211c20 + 8*k :=
    addr_sum 0x211c20 (8*k) (by simp; omega)
  unfold ExecVectorCell
  omega

theorem execVectorScale (h : k ≤ 40) : (bump k <<< 3) = bump (8*k) := by
  apply BitVec.eq_of_toNat_eq
  unfold bump
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,addr_nat (by omega),addr_nat (by omega)]
  omega

theorem execVectorNext (k : Nat) : bump (8*k) + 8#64 = bump (8*(k+1)) := by
  exact (bump_add (8*k) 8).trans (congrArg bump (by omega))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
