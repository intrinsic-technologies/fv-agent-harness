import Harness.Proofs.ProcessFileBytesVector
import Harness.Proofs.ProcessToolReads
import Harness.Spec.Channel.Harness.Workspace.Versions

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessFileBytes
open Harness.Spec.Headline.ToolIO JobChannel.HTTPS.Agent
open JobChannel.Harness.Workspace (splice splice_byte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem scalar_written (pin : Kernel.Proofs.Direct.pin = Harness.Spec.Runtime.large)
    {r : KernelRun} {i t pos : Nat} {p : Slot} {o : Files.Description} {u : Files.Inode}
    (hit : Hit r.state i t p o u pos) (number : nr r.state i = 1)
    (effect : Files.Effect r.state p i t) (present : pos < Files.size (fsRam r t) u) :
    Written r i t p u pos (Files.byte (fsRam r t) u pos) := by
  have entered := hit.entry
  rw [pin] at entered
  refine ⟨entered,hit.number,hit.applied,hit.positive,o,hit.file,?_⟩
  have positive := hit.positive
  have written := effect.result.resolve_left (Int.not_lt.mpr (Int.le_of_lt positive))
  unfold nr at number
  simp only [Files.Success,number] at written
  obtain ⟨o',u',file,_,_,_,_,_,_,publish⟩ := written
  obtain ⟨oeq,ueq⟩ := file_unique hit.file file
  subst o' u'
  have count : 0 < (r.state t).cpu.GPR[0].toNat := by
    rw [BitVec.toInt_eq_toNat_cond] at positive
    split at positive <;> omega
  obtain ⟨data,len,bytes,eq⟩ := publish count
  let base := start (r.state i) o u
  have offsetEq :
      (if Files.flags (fsRam r i) o &&& 0x400 ≠ 0 then Files.size (fsRam r i) u
       else Files.offset (fsRam r i) o) = base := by
    unfold base start
    dsimp only [fsRam]
    by_cases h : Files.flags (r.state i).cpu.external o &&& 0x400 = 0 <;> simp [h]
  have old : (Files.contents (fsRam r i) u).length = Files.size (fsRam r i) u :=
    List.length_ofFn
  have patch : Files.contents (fsRam r t) u = splice (Files.contents (fsRam r i) u) base data := by
    rw [splice,old,len,← offsetEq]
    exact eq
  have range : (base ≤ pos ∧ pos - base < (r.state t).cpu.GPR[0].toNat) ∨
      (Files.size (fsRam r i) u ≤ pos ∧ pos < base) := hit.covered
  have inside : pos < base + data.length := by omega
  have value : some (Files.byte (fsRam r t) u pos) = (Files.contents (fsRam r t) u)[pos]? := by
    rw [List.getElem?_eq_getElem (by rw [Files.contents,List.length_ofFn]; exact present)]
    simp only [Files.contents,List.getElem_ofFn]
  rw [patch,splice_byte,old] at value
  rcases range with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have index : pos - base < data.length := by omega
    rw [ite_eq_right (Nat.not_lt.mpr lo),ite_eq_left inside,List.getElem?_eq_getElem index] at value
    refine .inl ⟨lo,hi,?_⟩
    have scalar : (r.state i).cpu.GPR[0] = 1 := BitVec.eq_of_toNat_eq number
    rw [ite_eq_left scalar,Option.some.inj value]
    exact bytes _ index
  · rw [ite_eq_left hi,ite_eq_left lo] at value
    exact .inr ⟨lo,hi,Option.some.inj value⟩

end Harness.Proofs.ProcessToolFiles
