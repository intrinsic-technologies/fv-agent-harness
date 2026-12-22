import Kernel.Proofs.ScheduleRunValidate
import Kernel.Proofs.ScheduleRunPop
import Kernel.Proofs.ScheduleRunSlotSave
import Kernel.Proofs.ScheduleRunFinish
import Kernel.Proofs.ScheduleRunBuffer
import Kernel.Proofs.UserAllocRunSlotCount
import Kernel.Proofs.SysTransitionHandoff

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule (stackTF procTF cell)
open Kernel.Proofs.Direct.Schedule.UserReturn (UserStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip207199 : Site 0x207199 (Direct.UserAlloc.andRaxImm32 0xffff8cff) :=
  ⟨UserAlloc.andRaxImm32_ok _,Direct.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

def flagsRam (m : Ram) := memStore m 0x123ffe8 (Direct.SysTransition.sanitize (memLoad m 0x123ffe8 64))

variable {x y z : View} {m : Ram} {i : Fin 16} {ret entry sp : Addr}

theorem sanitize (h : AtFrame m 0x207191 x) :
    Cert 4 x (AtFrame (flagsRam m) 0x2071ab) := by
  apply Cert.atPc h.pc
  slot_step ip207191 with [h.sp,h.ram]
  · slot_guard [h.sp]
  slot_step ip207199 with [Direct.UserAlloc.andRaxImm32,Direct.UserAlloc.and_value]
  slot_step ip20719f with []
  slot_step ip2071a3 with [h.sp,h.ram]
  · slot_guard [h.sp]
  apply Cert.done
  refine ⟨rfl,?_,?_⟩
  · simp [h.sp]
  · rfl

theorem prepare_iret (pc : x.pc = 0x20715c) (tf : x.regs[7] = 0x123ff50)
    (ok : ValidFrame x.ram) : Cert 31 x (Popped (flagsRam x.ram)) := by
  refine (validate pc tf ok).bind (m := 20) fun _ v => ?_
  refine (sanitize v).bind (m := 16) fun _ q => ?_
  have pop := pop_gprs q.pc q.sp
  rw [q.ram] at pop
  exact pop

theorem Restored.word (h : Restored i ret x y) (j : Nat) (hj : j < 22) :
    WordAt y.ram (cell stackTF j) (memLoad y.ram (cell stackTF j) 64) := by
  rw [(h.words j hj).read]
  exact h.words j hj

theorem Restored.stack (h : Restored i ret x y) (ok : ValidFrame y.ram) :
    UserStack (flagsRam y.ram) (userIP y.ram) (userSP y.ram)
      (Direct.SysTransition.sanitize (memLoad y.ram 0x123ffe8 64)) := by
  have cs : WordAt y.ram 0x123ffe0 (userCS y.ram) := h.word 18 (by decide)
  have ss : WordAt y.ram 0x123fff8 (userSS y.ram) := h.word 21 (by decide)
  rw [ok.1] at cs
  rw [ok.2.1] at ss
  exact ⟨(h.word 17 (by decide)).past _ _ (by decide),cs.past _ _ (by decide),
    WordAt.write _ _ _,(h.word 20 (by decide)).past _ _ (by decide),ss.past _ _ (by decide)⟩

theorem Restored.initial (h : Restored i ret x y) (ctx : RoleLoader.Context x.ram i entry sp)
    (ipLow : entry.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    ValidFrame y.ram ∧ userIP y.ram = entry ∧ userSP y.ram = sp ∧
      memLoad y.ram 0x123ffe8 64 = 2 := by
  have words := (h.loaded ctx).2
  have ip : userIP y.ram = entry := (words 17 (by decide)).read
  have rsp : userSP y.ram = sp := (words 20 (by decide)).read
  exact ⟨⟨(words 18 (by decide)).read,(words 21 (by decide)).read,
    (by rw [ip]; exact ipLow),(by rw [rsp]; exact spLow)⟩,ip,rsp,(words 19 (by decide)).read⟩

theorem Restored.pop_rax (h : Restored i ret x y) (p : Popped (flagsRam y.ram) z) :
    z.regs[0] = memLoad x.ram (procTF i + 112) 64 := by
  rw [p.r0,flagsRam,read_past _ _ _ _ _ (by decide),h.rax]

theorem Restored.first (h : Restored i 0x2071e4 x y) (mode : y.regs[0] ≠ 0)
    (ok : ValidFrame y.ram) : Cert 35 y (Popped (flagsRam y.ram)) := by
  refine (first_iret h.pc mode).bind (m := 31) fun z q => ?_
  have tf : z.regs[7] = 0x123ff50 := by rw [q.regs]; simp [View.put,h.sp,stackTF]
  have v := prepare_iret q.pc tf (by rw [q.ram]; exact ok)
  rw [q.ram] at v
  exact v

theorem initial_return (pc : x.pc = 0x201fc1) (r12 : x.regs[12] = stride i)
    (tf : x.regs[3] = stackTF) (rsp : x.regs[4] = 0x123ff20)
    (rd : memLoad x.ram 0x123ff48 64 = 0x2071e4) (ctx : RoleLoader.Context x.ram i entry sp)
    (ipLow : entry.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Cert 156 x (fun z => ∃ y, Restored i 0x2071e4 x y ∧ Popped (flagsRam y.ram) z ∧
      UserStack z.ram entry sp (Direct.SysTransition.sanitize 2) ∧ z.regs[0] = 0) := by
  refine (schedule_return pc r12 tf rsp rd (by decide)).bind (m := 35) fun y h => ?_
  obtain ⟨ok,ip,rsp',fl⟩ := h.initial ctx ipLow spLow
  refine (h.first (by rw [(h.loaded ctx).1]; decide) ok).weaken fun z p => ?_
  refine ⟨y,h,p,?_,?_⟩
  · have stack := h.stack ok
    rw [ip,rsp',fl,← p.ram] at stack
    exact stack
  · rw [h.pop_rax p]
    exact ctx.words 14 (by decide)

end Kernel.Proofs.Direct.SlotModel.Schedule
