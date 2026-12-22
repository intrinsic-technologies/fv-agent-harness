import Kernel.Proofs.BusCallDecode
import Kernel.Proofs.BusCallStore

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem call_rel32 [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16}
    (s : BusCpu) (A : AddressSpace) (disp : BitVec 32) : CallRel32 live i s A disp := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed stack cs hc low mapped cov
  have hlow : s.RIP.toNat + 5 ≤ memoryLimit Uart.Bus :=
    hc.below (by simp [encodeCallRel32]) (by simp [encodeCallRel32])
  refine callStore (live := live) (i := i) s A false 5 _ ready backed stack cs low mapped cov ?_
  intro u ht called hrep hcs hlma
  have run := UserInstr.Branch.Called.relative (off := disp.signExtend 64) called ht.machine ht.cpl
    (in64BitMode_of_flatCode64 ht.flat ht.machine.lma) (legacyContext s.DS)
  exact IRQ.Library.Kernel.Proofs.Direct.UserStepBus.call_rel32_step_of_call s ready disp
    hc.bytesAt hlow u run hrep hcs hlma

end Kernel.Proofs.Direct.UserStepBus
