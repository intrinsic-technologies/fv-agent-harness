import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.PrepMsr
open X86Proofs

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

structure Setup (pc next : Addr) (op : Form) (update : Vector Addr 32 → Vector Addr 32) :
    Prop where
  code : Encoded pc op.bytes
  running : pc ≠ 0x208000 ∧ pc ≠ 0x2074a0
  inside : inText next
  guard : ∀ x, op.guard x
  effects : ∀ (r : Vector Addr 32) (f : Addr) (m : X86.Machine.Ram) (q : Sample),
    let d := op.eval ⟨pc,r,f,m⟩ q
    d.pc = next ∧ d.regs = update r ∧ d.write = .none

private theorem zero_out (q : Bool) (v : Addr) :
    (xorSpec q (v.setWidth 32) (v.setWidth 32)).1.setWidth 64 = 0 := by
  rw [Form.xor_self]
  rfl

local macro "setup_register" : tactic => `(tactic| (
  refine ⟨by decide +kernel, by decide, by unfold inText; decide, fun _ => trivial, ?_⟩
  intro r f m q
  refine ⟨rfl,?_,rfl⟩
  first
  | rfl
  | exact congrArg (fun v => r.set 0 v) (zero_out (oracleBit q.oracle) r[0])
  | exact congrArg (fun v => r.set 2 v) (zero_out (oracleBit q.oracle) r[2])
  | simp only [Form.shr64, Form.alu, Form.shr_value, BitVec.setWidth_eq]
    rfl))

theorem ip2002e6 : Setup 0x2002e6 0x2002e8 (Form.xor32 0xc0) (fun r => r.set 0 0) := by
  setup_register

theorem ip2002eb : Setup 0x2002eb 0x2002f0 (Form.imm32 0xb9 0xc0000081)
    (fun r => r.set 1 0xc0000081) := by setup_register

theorem ip2002f0 : Setup 0x2002f0 0x2002f2 (Form.xor32 0xc0) (fun r => r.set 0 0) := by
  setup_register

theorem ip2002f2 : Setup 0x2002f2 0x2002f7 (Form.imm32 0xba 0x180008)
    (fun r => r.set 2 0x180008) := by setup_register

theorem ip2002f9 : Setup 0x2002f9 0x2002fe (Form.imm32 0xb9 0xc0000082)
    (fun r => r.set 1 0xc0000082) := by setup_register

theorem ip2002fe : Setup 0x2002fe 0x200305 (Form.signed32 0x48 0xc0 0x207070)
    (fun r => r.set 0 0x207070) := by setup_register

theorem ip200305 : Setup 0x200305 0x200308 (Form.move 0x48 0xc2)
    (fun r => r.set 2 r[0]) := by setup_register

theorem ip200308 : Setup 0x200308 0x20030c (Form.shr64 0x48 0xea 32)
    (fun r => r.set 2 (r[2] >>> 32)) := by setup_register

theorem ip20030e : Setup 0x20030e 0x200313 (Form.imm32 0xb9 0xc0000084)
    (fun r => r.set 1 0xc0000084) := by setup_register

theorem ip200313 : Setup 0x200313 0x200318 (Form.imm32 0xb8 0x44700)
    (fun r => r.set 0 0x44700) := by setup_register

theorem ip200318 : Setup 0x200318 0x20031a (Form.xor32 0xd2) (fun r => r.set 2 0) := by
  setup_register

theorem ip20031c : Setup 0x20031c 0x200321 (Form.imm32 0xb9 0xc0000100)
    (fun r => r.set 1 0xc0000100) := by setup_register

theorem ip200321 : Setup 0x200321 0x200323 (Form.xor32 0xc0) (fun r => r.set 0 0) := by
  setup_register

theorem ip200323 : Setup 0x200323 0x200325 (Form.xor32 0xd2) (fun r => r.set 2 0) := by
  setup_register

theorem ip200327 : Setup 0x200327 0x20032c (Form.imm32 0xb9 0xc0000101)
    (fun r => r.set 1 0xc0000101) := by setup_register

theorem ip20032e : Setup 0x20032e 0x200335 (Form.signed32 0x48 0xc7 0x20c040)
    (fun r => r.set 7 0x20c040) := by setup_register

end Kernel.Proofs.Direct.PrepMsr
