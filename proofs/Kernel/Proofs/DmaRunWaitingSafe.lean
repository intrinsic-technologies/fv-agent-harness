import Kernel.Proofs.DmaRunNotify
import Kernel.Proofs.DmaRunSafeAdmin

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device}

theorem Waiting.safe (wait : Waiting cfg d m) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) :
    SafeAdmin d m := by
  intro tail live
  obtain ⟨k,head,next,owed⟩ := wait tail live
  obtain ⟨cmd,rd,fields,_⟩ := destroy_read dma owed
  rw [head,next]
  have ne : field cmd 2 1 ≠ 9 := by
    cases k <;> rw [fields.1] <;> decide
  exact ⟨by cases k <;> decide,cmd,rd,fun h => (ne h).elim,fun h => (ne h).elim⟩

end Kernel.Proofs.Direct.DmaRun
