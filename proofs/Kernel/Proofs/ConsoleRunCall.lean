import Kernel.Proofs.ConsoleRunGuard
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.Console.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ip20a3ee : Site 0x20a3ee (Form.call 0x8d) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a445 : Site 0x20a445 (Form.call 0x36) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a467 : Site 0x20a467 (Form.call 0x14) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a480 : Site 0x20a480 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a481 : Site 0x20a481 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20a484 : Site 0x20a484 (Form.imm32 0xb9 0x30d40) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a489 : Site 0x20a489 (Form.imm32 0xba 0xea600005) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a48e : Site 0x20a48e (Form.imm32 0xbe 1) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a496 : Site 0x20a496 (Form.nop [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a4c2 : Site 0x20a4c2 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a4c3 : Site 0x20a4c3 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

inductive Call : Addr → Addr → Prop
  | setup : Call 0x20a3ee 0x20a3f3
  | send : Call 0x20a445 0x20a44a
  | finish : Call 0x20a467 0x20a46c

variable {pc ret bp : Addr} {x y : View} {m r : Ram}

theorem Call.site (h : Call pc ret) :
    ∃ disp, Site pc (Form.call disp) ∧ pc + 5 + disp.signExtend 64 = 0x20a480 ∧ pc + 5 = ret := by
  cases h with
  | setup => exact ⟨_,ip20a3ee,rfl,rfl⟩
  | send => exact ⟨_,ip20a445,rfl,rfl⟩
  | finish => exact ⟨_,ip20a467,rfl,rfl⟩

theorem Call.low (h : Call pc ret) : ret.toNat < 2^30 := by cases h <;> decide

def save (m : Ram) (ret bp : Addr) :=
  memStore (memStore m 0x123fd38 ret) 0x123fd30 bp

structure Saved (ret bp : Addr) (m : Ram) : Prop where
  pc : memLoad m 0x123fd38 64 = ret
  base : memLoad m 0x123fd30 64 = bp

theorem save_frame (m : Ram) (ret bp : Addr) :
    Frame (fun p => ¬ Window 0x123fd30 16 p) m (save m ret bp) := by
  direct_frame [save]

theorem save_read (m : Ram) (ret bp : Addr) : Saved ret bp (save m ret bp) := by
  constructor <;> direct_readback [save]

theorem Saved.frame (h : Saved ret bp m) (mem : Frame (Window 0x123fd30 16) m r) :
    Saved ret bp r := by
  have inside : Inside (Window 0x123fd30 16) 0x123fd30 16 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(mem.load (n := 64) (inside.sub 8 8 (by decide))).trans h.pc,
    (mem.load (n := 64) (inside.sub 0 8 (by decide))).trans h.base⟩

structure Entered (ret : Addr) (x y : View) : Prop where
  ip : y.pc = 0x20a493
  sp : y.regs[4] = 0x123fd30
  count : y.regs[1] = bump 200000
  port : y.regs[2] = statusPort
  one : y.regs[6] = 1
  keep : KeepsRegs [1,2,4,5,6] x.regs y.regs
  ram : y.ram = save x.ram ret x.regs[5]

theorem enter (call : Call pc ret) (ip : x.pc = pc) (sp : x.regs[4] = 0x123fd40) :
    NicExec.GuardCert 6 x (Entered ret x) := by
  obtain ⟨disp,site,target,after⟩ := call.site
  refine NicExec.GuardCert.call site 0x20a480 ret target after (by decide) ip ?_ ?_ ?_
  · direct_normalize
    direct_guard [sp]
  · change 0x62a9dc ≤ (x.regs[4] - 8).toNat
    rw [sp]; decide
  refine NicExec.GuardCert.issue ip20a480 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_normalize
  · direct_guard [sp]
  · guard_stores [sp]
  console_read ip20a481
  console_read ip20a484
  console_read ip20a489
  console_read ip20a48e
  apply NicExec.GuardCert.done
  simp only [sp]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp [bump]
  · simp [statusPort,Uart.page]
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · simp [save]

structure Returned (ret bp : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fd40
  base : y.regs[5] = bp
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = x.ram

theorem leave (call : Call pc ret) (ip : x.pc = 0x20a4c2) (sp : x.regs[4] = 0x123fd30)
    (stack : Saved ret bp x.ram) : NicExec.GuardCert 2 x (Returned ret bp x) := by
  apply NicExec.GuardCert.atPc ip
  console_read ip20a4c2
  · direct_guard [sp]
  refine returnTo ip20a4c3 ret call.low rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [sp]
  · rw [sp]; exact stack.pc
  apply NicExec.GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [sp]
  · simpa [sp] using stack.base
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

end Kernel.Proofs.Direct.Console.Wait
