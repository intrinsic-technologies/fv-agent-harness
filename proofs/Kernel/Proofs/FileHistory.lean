import Kernel.Proofs.FileHistorySpec
import Kernel.Proofs.ProcessFilesHandlers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FileHistory

open X86.Machine Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open ProcessFiles (HistoryFor)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState}

theorem select
    (read : HistoryFor w e sig b 0)
    (write : HistoryFor w e sig b 1)
    (openFile : HistoryFor w e sig b 4)
    (close : HistoryFor w e sig b 5)
    (seek : HistoryFor w e sig b 6)
    (stat : HistoryFor w e sig b 8)
    (chmod : HistoryFor w e sig b 10)
    (listDir : HistoryFor w e sig b 11)
    (mkdir : HistoryFor w e sig b 12)
    (unlink : HistoryFor w e sig b 14)
    (renameFile : HistoryFor w e sig b 15)
    (fork : HistoryFor w e sig b 22)
    (exec : HistoryFor w e sig b 23)
    (dup : HistoryFor w e sig b 28)
    {x : PlatformState} {i : Slot} (file : Files.Number x i) :
    HistoryFor w e sig b x.cpu.GPR[0].toNat := by
  rcases file with path | ⟨fd, _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at path
    rcases path with h|h|h|h|h|h|h|h|h <;> rw [h] <;> assumption
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at fd
    rcases fd with h|h|h|h|h <;> rw [h] <;> assumption

theorem ofHandlers
    (handlers : ∀ {w e sig b}, Booted pin w e b → ∀ {x : PlatformState} {i : Slot},
      Files.Number x i → HistoryFor w e sig b x.cpu.GPR[0].toNat) : AtCuts := by
  intro w e sig b boot k n _ cov
  have choose {i : Slot} {j : Nat} (file : Files.Number (traceWith e sig b j) i) :
      HistoryFor w e sig b (nr (traceWith e sig b) j) := handlers boot file
  constructor
  · intro i j t _ le call file app
    exact (choose file).applied boot (cov.mono le) call rfl file app
  · intro i j l _ lt le call file user
    exact (choose file).dispatched boot (cov.mono le) call rfl file lt user
  · intro i j l _ le call file next
    exact (choose file).returned boot (cov.mono le) call rfl file next

end Kernel.Proofs.Direct.FileHistory
