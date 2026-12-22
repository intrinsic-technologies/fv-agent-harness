import Kernel.Proofs.ScheduleRunIretSites
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

slot_rule Schedule.ip2071ab
slot_rule Schedule.ip2071ad
slot_rule Schedule.ip2071af
slot_rule Schedule.ip2071b1
slot_rule Schedule.ip2071b3
slot_rule Schedule.ip2071b5
slot_rule Schedule.ip2071b7
slot_rule Schedule.ip2071b9
slot_rule Schedule.ip2071bb
slot_rule Schedule.ip2071bc
slot_rule Schedule.ip2071bd
slot_rule Schedule.ip2071be
slot_rule Schedule.ip2071bf
slot_rule Schedule.ip2071c0
slot_rule Schedule.ip2071c1
slot_rule Schedule.ip2071c2

structure Upper (m : Ram) (y : View) : Prop where
  r15 : y.regs[15] = memLoad m 0x123ff50 64
  r14 : y.regs[14] = memLoad m 0x123ff58 64
  r13 : y.regs[13] = memLoad m 0x123ff60 64
  r12 : y.regs[12] = memLoad m 0x123ff68 64
  r11 : y.regs[11] = memLoad m 0x123ff70 64
  r10 : y.regs[10] = memLoad m 0x123ff78 64
  r9 : y.regs[9] = memLoad m 0x123ff80 64
  r8 : y.regs[8] = memLoad m 0x123ff88 64

structure PoppedHigh (m : Ram) (y : View) : Prop extends Upper m y where
  pc : y.pc = 0x2071bb
  sp : y.regs[4] = 0x123ff90
  ram : y.ram = m

structure Popped (m : Ram) (y : View) : Prop extends Upper m y where
  pc : y.pc = 0x2071c6
  sp : y.regs[4] = 0x123ffd8
  ram : y.ram = m
  r5 : y.regs[5] = memLoad m 0x123ff90 64
  r7 : y.regs[7] = memLoad m 0x123ff98 64
  r6 : y.regs[6] = memLoad m 0x123ffa0 64
  r2 : y.regs[2] = memLoad m 0x123ffa8 64
  r1 : y.regs[1] = memLoad m 0x123ffb0 64
  r3 : y.regs[3] = memLoad m 0x123ffb8 64
  r0 : y.regs[0] = memLoad m 0x123ffc0 64

variable {x : View} {m : Ram}

theorem pop_high (pc : x.pc = 0x2071ab) (sp : x.regs[4] = 0x123ff50) :
    Cert 8 x (PoppedHigh x.ram) := by
  apply Cert.atPc pc
  slot_step ip2071ab with [sp]
  · slot_guard [sp]
  slot_step ip2071ad with [sp]
  · slot_guard [sp]
  slot_step ip2071af with [sp]
  · slot_guard [sp]
  slot_step ip2071b1 with [sp]
  · slot_guard [sp]
  slot_step ip2071b3 with [sp]
  · slot_guard [sp]
  slot_step ip2071b5 with [sp]
  · slot_guard [sp]
  slot_step ip2071b7 with [sp]
  · slot_guard [sp]
  slot_step ip2071b9 with [sp]
  · slot_guard [sp]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_,rfl⟩
  all_goals simp

theorem pop_low (h : PoppedHigh m x) : Cert 8 x (Popped m) := by
  apply Cert.atPc h.pc
  slot_step ip2071bb with [h.sp]
  · slot_guard [h.sp]
  slot_step ip2071bc with [h.sp]
  · slot_guard [h.sp]
  slot_step ip2071bd with [h.sp]
  · slot_guard [h.sp]
  slot_step ip2071be with [h.sp]
  · slot_guard [h.sp]
  slot_step ip2071bf with [h.sp]
  · slot_guard [h.sp]
  slot_step ip2071c0 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip2071c1 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip2071c2 with [h.sp]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_,h.ram,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [h.ram,h.r15,h.r14,h.r13,h.r12,h.r11,h.r10,h.r9,h.r8]

theorem pop_gprs (pc : x.pc = 0x2071ab) (sp : x.regs[4] = 0x123ff50) :
    Cert 16 x (Popped x.ram) :=
  (pop_high pc sp).bind (m := 8) fun _ => pop_low

end Kernel.Proofs.Direct.SlotModel.Schedule
