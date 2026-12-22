import Kernel.Proofs.FsRunRows
import Kernel.Proofs.KernelTables.RuntimeFdTables

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {p j i n : Nat} {m : Ram}

theorem free_bound (m : Ram) (n : Nat) : PipeCreate.freeCount m n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [PipeCreate.freeCount]
    split <;> omega

theorem Rows.remaining (h : Rows p j m) (le : i ≤ 128) :
    PipeCreate.freeCount m i = i-j := by
  induction i with
  | zero => simp [PipeCreate.freeCount]
  | succ i ih =>
    rw [PipeCreate.freeCount,ih (by omega)]
    change i-j + (if memLoad m (openFileAddr lm i) 32 = 0 then 1 else 0) = _
    rw [h.refs (by omega)]
    by_cases lt : i < j
    · rw [ite_eq_left lt,ite_eq_right (by decide)]
      omega
    · rw [ite_eq_right lt,ite_eq_left rfl]
      omega

theorem BootPipes.enough (h : BootPipes p m) : 2 ≤ PipeCreate.freeCount m 128 := by
  rw [h.rows.remaining (Nat.le_refl _)]
  have := h.bound
  omega

theorem Rows.first (h : Rows p j m) (start : i ≤ j) (reach : j < i+n) (small : j < 128) :
    firstUnused m i n = some j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [firstUnused]
    change (if memLoad m (openFileAddr lm i) 32 = 0 then some i else firstUnused m (i+1) n) = _
    rw [h.refs (by omega)]
    by_cases hit : i = j
    · subst i
      rw [ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl]
    · rw [ite_eq_left (show i < j by omega),ite_eq_right (by decide)]
      exact ih (by omega) (by omega)

theorem BootPipes.first (h : BootPipes p m) (start : i ≤ p) (reach : p < i+n) :
    PipeCreate.firstPipe m i n = some p := by
  have bound := h.bound
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [PipeCreate.firstPipe]
    change (if memLoad m (pipeAddr lm i) 32 = 0 then some i
      else PipeCreate.firstPipe m (i+1) n) = _
    rw [h.used (by omega)]
    by_cases hit : i = p
    · subst i
      rw [ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl]
    · rw [ite_eq_left (show i < p by omega),ite_eq_right (by decide)]
      exact ih (by omega) (by omega)

theorem BootPipes.search (h : BootPipes p m) (small : p < 4) :
    PipeCreate.firstPipe m 0 16 = some p ∧
    let r := PipeCreate.initPipe m p
    firstUnused r 0 128 = some (2*p) ∧
    let w := PipeCreate.endpointMemory r p false 0x123ff98 (some (2*p))
    firstUnused w 0 128 = some (2*p+1) ∧
    BootPipes (p+1) (PipeCreate.endpointMemory w p true 0x123ff9c (some (2*p+1))) := by
  have rows := h.rows.header (by omega)
  have reader := rows.endpoint (by omega) p false rfl
  have save (u : Ram) : Frame PipeArea u (memStore u 0x123ff98 (BitVec.ofNat 32 (2*p))) := by
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
    intro b inside lo _
    change 0x123ff98 ≤ b.toNat at lo
    unfold PipeArea at inside
    omega
  have writer := reader.frame (save _)
  exact ⟨h.first (by omega) (by omega),rows.first (by omega) (by omega) (by omega),
    writer.first (by omega) (by omega) (by omega),h.install small⟩

end Kernel.Proofs.Direct.FsRun
