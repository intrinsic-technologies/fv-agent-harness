import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotStoreSpec
import Kernel.Proofs.BusCallSpec

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (input bindAt)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {home : Window.Home} {live : Window.Present} {known : Nat → Bool}
  {s : Virtual.Cpu home live} {x : PlatformState} {p : Fin 16} {e : PlatformEnv}

theorem callRegister {v : Kernel.Proofs.Direct.BusCpu}
    (h : RegAgree known s v) (b : BitVec 1) (lo : BitVec 3) :
    (Operand.reg (gprNumber 0 b lo) : Operand 64).read s =
      (Operand.reg (gprNumber 0 b lo) : Operand 64).read v := by
  rw [Operand.read_reg64,Operand.read_reg64]
  exact h.gpr ⟨_,gprNumber_zero_lt b lo⟩

theorem nearCallOfMem (slotSpan : SlotSpan)
    (ax : Agree p known s x) (h : Kernel.Proofs.Direct.UserRun.Ready p x)
    (pre : List UInt8) (am : AddrMode)
    (live8 : ∀ k < 8, Window.IsMapped live
      ((am.addrAt s (pre.length + 2 + am.tail.length)).toNat + k))
    (bus : letI := bindAt e x
      Kernel.Proofs.Direct.UserStepBus.CallM64 live p (input e x) (slotSpace p live) pre am) :
    letI := bindAt e x
    let len := pre.length + 2 + am.tail.length
    Kernel.Proofs.Direct.UserStepBus.NearCall live p (input e x) (slotSpace p live)
      (pre ++ encodeCallM64 am) len
      (memLoad s.external (am.addrAt s len) 64) := by
  let len := pre.length + 2 + am.tail.length
  let lin := am.addrAt s len
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have linP : am.addrAt (input e x) len = lin := by
    show am.addr (input e x) (BitVec.add (input e x).RIP (BitVec.ofNat 64 len)) = lin
    rw [← rb.rip]
    exact (rb.addr am _).symm
  have translated := slotSpan p live8
  have eq : memLoad s.external lin 64 = memLoad (Kernel.Spec.Machine.View.mk
      (a := slotSpace p live) (input e x).external.ram) lin 64 := by
    apply memLoad_congr
    intro k hk
    have m := ax.bytes _ (live8 k hk)
    change PhysicalMemory.read s.external (BitVec.ofNat 64 (lin.toNat + k)) = _ at m
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at m
    change PhysicalMemory.read s.external (lin + BitVec.ofNat 64 k) =
      ((slotSpace p live).vaToPa (lin + BitVec.ofNat 64 k)).bind
        (fun pa => (input e x).external.ram[pa]?)
    rw [m,translated k hk]
    rfl
  have near := bus
    (by split
        · exact h.ssCode
        · show x.cpu.DS.is_code.isSome = true
          rw [h.segments.dsRole.code]; rfl)
    (by split
        · exact h.ssData
        · show x.cpu.DS.is_64bit_mode_data_segment.isSome = true
          rw [h.segments.dsRole.data]; rfl)
    (by split
        · show x.cpu.SS.is_stack.isSome = true
          rw [h.roles.stack]; rfl
        · show x.cpu.DS.is_stack.isSome = true
          rw [h.segments.dsRole.stack]; rfl)
    (by rw [linP]; exact live8) (by rw [linP]; exact translated)
  rw [linP,← eq] at near
  exact near

end Harness.Proofs.ProcessSlotTransport
