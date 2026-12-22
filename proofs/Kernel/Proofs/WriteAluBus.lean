import Kernel.Proofs.WriteAluAccess
import Kernel.Proofs.WriteAluDecode

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware

theorem writeAluBus : WriteAluBus := by
  intro inst live i s A op rex hrex am hv hx hb
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc lin mem out mapped cov
  have low : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    rw [WriteAlu.encoding] at hc
    have := am.tail_length_le
    have := hc.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  exact writeAluAccess (live := live) (i := i) s A (if am.isStack = true then s.SS else s.DS)
    (3 + am.tail.length) lin (op.result rex s) 0
    (.inr (.inr (.inr (.inl rfl)))) ready backed sc sm ss
    mapped cov (IRQ.Library.Kernel.Proofs.Direct.UserStepBus.WriteAlu.stepOfAccess
      s ready op rex hrex am hv hx hb hc.bytesAt low)

end Kernel.Proofs.Direct.UserStepBus
