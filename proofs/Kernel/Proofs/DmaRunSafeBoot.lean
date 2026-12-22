import Kernel.Proofs.DmaRunPollReady
import Kernel.Proofs.DmaRunSafeEarly
import Kernel.Proofs.RunServiceSafeAdmin

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192

variable {cfg : Config} {d : Device} {m : Ram}

theorem BootPoll.safeAdmin (p : BootPoll cfg d m) : SafeAdmin d m := by
  intro tail hit
  obtain ⟨h,lo,hi,pending,_,bytes,_⟩ := p.pending (by simp [hit])
  rw [p.single tail hit,pending.head]
  refine ⟨?_,_,bytes.read (by omega),NicExec.Admin.safeRequest lo hi⟩
  have small : h + 1 < 65536 := by omega
  have delta : (h+1+65536-h%65536)%65536 = 1 := by omega
  simp [advance,guard,small,delta]

theorem LivePoll.safeAdmin (p : LivePoll cfg d m) : SafeAdmin d m :=
  p.program.safeAdmin

theorem PollReady.safeAdmin (p : PollReady cfg d m) : SafeAdmin d m := by
  cases p with
  | early q => exact q.safeAdmin
  | boot q => exact q.safeAdmin
  | live q => exact q.safeAdmin

end Kernel.Proofs.Direct.DmaRun
