import Harness.Proofs.ServiceObservableCalendarControl
import Harness.Proofs.ServiceObservableCalendarMemory
import Harness.Proofs.ProcessSlotRegAluAdc
import Harness.Proofs.ProcessSlotRegAluSbb

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem Calendar.carry {r : KernelRun} {k t : Nat} (add : RegAdcTransport)
    (sub : RegSbbTransport) (p : Horizon r k t) : Calendar.Carry r t := by
  constructor
  · refine Calendar.execute (form := @regAdcForm) add p
      (raw := [0x41,0x81,0xD3,0x6D,0x01,0x00,0x00])
      (Ops.pinned10e7 (σ := Slot.Mem) (by decide)) ?_
    intro _ _ _ _
    exact ⟨by decide, .adc_r32_imm32_rex 0x41 0xd3 0x16d (by decide) (by decide) (by decide),
      fun b on => Calendar.noFlags (i := 0x10e7)
        (next := regAluFlags false (knownAt (pcAt 0x10e7))) (by decide) b on.2⟩
  · refine Calendar.execute (form := @regSbbForm) sub p (raw := [0x45,0x19,0xD2])
      (Ops.pinned10fd (σ := Slot.Mem) (by decide)) ?_
    intro _ _ _ _
    exact ⟨by decide, .sbb_r32_r32_rex 0x45 0xd2 (by decide) (by decide),
      fun b on => Calendar.noFlags (i := 0x10fd)
        (next := regAluFlags false (knownAt (pcAt 0x10fd))) (by decide) b on.2⟩

theorem calendarSites (alu : RegAluTransport) (logic : RegLogicTransport)
    (move : RegMove.SubsetReplay) (jump : JumpTransport) (test : CondStep)
    (mul : MulRegStep) (load : MovLoadTransport) (extend : ExtendTransport)
    (store : StoreTransport) (stack : StackTransport) (ret : RetTransport)
    (add : RegAdcTransport) (sub : RegSbbTransport) : CalendarSites := by
  intro r k t p _
  exact Calendar.range (Calendar.logical logic p) (Calendar.control jump test p)
    (Calendar.memory load extend store p) (Calendar.moves move p)
    (Calendar.arithmetic alu p) (Calendar.products mul p)
    (Calendar.carry add sub p) (Calendar.stack stack ret p)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
