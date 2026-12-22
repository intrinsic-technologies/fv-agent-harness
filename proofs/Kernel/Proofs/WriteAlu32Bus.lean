import Kernel.Proofs.WriteAluAccess
import Kernel.Proofs.WriteAlu32Decode

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware

theorem writeAlu32Bus : WriteAlu32Bus := by
  intro inst live i s A op rex hrex am hv hx hb
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc lin mem out mapped cov
  have low : s.RIP.toNat + (rex.toList.length + 2 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have short : rex.toList.length ≤ 1 := by cases rex <;> simp
    rw [WriteAlu.encoding32] at hc
    have := am.tail_length_le
    have := hc.below (by simp only [List.length_append,List.length_cons]; omega) (by simp; omega)
    simp only [List.length_cons,List.length_append] at this
    omega
  exact writeAluAccess (live := live) (i := i) s A (if am.isStack = true then s.SS else s.DS)
    (rex.toList.length + 2 + am.tail.length) lin (op.result32 rex s) 0
    (.inr (.inr (.inl rfl))) ready backed sc sm ss
    mapped cov (IRQ.Library.Kernel.Proofs.Direct.UserStepBus.WriteAlu.stepOfAccess32
      s ready op rex hrex am hv hx hb hc.bytesAt low)

end Kernel.Proofs.Direct.UserStepBus
