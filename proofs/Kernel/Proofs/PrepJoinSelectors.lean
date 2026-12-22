import Kernel.Proofs.PrepParamsByteRegs
import X86Proofs.Instructions.Mov.Generated.R16Imm16.Step
import X86Proofs.Instructions.Xor.Generated.RR.Step

namespace Kernel.Proofs.Direct.PrepJoin.Selectors
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open PrepParams
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

irq_rule X86Proofs.mov_r16_imm16_step
irq_rule X86Proofs.xor_r16_r16_step

def movAx (v : BitVec 16) : Form :=
  byteWrite (0x66 :: 0xb8 :: immBytes 16 v) 0 fun _ => v

def xorAx : Form where
  bytes := [0x66,0x31,0xc0]
  book := record 3 (.bits 1) (fun _ => false)
  guard := noGuard
  eval x q :=
    let ax := x.regs[0].setWidth 16
    let out := xorSpec (oracleBit q.oracle) ax ax
    ⟨x.pc+3,x.put 0 (mergeGPR 16 out.1 x.regs[0]),out.2.store x.flags,.none⟩

theorem encoded :
    Encoded 0x2001da (movAx 0x10).bytes ∧ Encoded 0x20024d (movAx 0x30).bytes ∧
    Encoded 0x200254 xorAx.bytes := by decide +kernel

theorem movAx_step (v : BitVec 16) : RegStep (movAx v) := by
  intro σ mem inst tr ev model s _ _ h code low
  have step := IRQ.Library.X86Proofs.mov_r16_imm16_step s h [0x66]
    (by simpa using scanPrefix_66) (by decide) rfl rfl rfl 0xb8 (by decide) v code low
  refine ⟨rfl,_,step,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  change (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process» then
    BitVec.add s.RIP 4#64 else s.RIP) = BitVec.add s.RIP 4#64
  rw [h.ready.repeatClear,h.ready.msr]
  rfl

theorem xorAx_step : RegStep xorAx := by
  intro σ mem inst tr ev model s _ _ h code low
  have step := IRQ.Library.X86Proofs.xor_r16_r16_step s h 0xc0 rfl code low
  refine ⟨rfl,_,step,rfl,?_,?_,rfl,rfl,rfl,rfl⟩
  · exact fixedPart_afterStep_writeOutputs s 3 (n := 16) 0
      (fun t => xorSpec (oracleBit t.oracle) ((Operand.reg 0).read t)
        ((Operand.reg 0).read t)) 1 (BitVec.add s.RIP 3#64)
  change (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process» then
    BitVec.add s.RIP 3#64 else s.RIP) = BitVec.add s.RIP 3#64
  rw [h.ready.repeatClear,h.ready.msr]
  rfl

theorem low (v : BitVec 16) (x : Addr) : (mergeGPR 16 v x).setWidth 16 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change ((X86.Runtime.setSlice x 0 16 v).setWidth 16).getLsbD k = _
  rw [BitVec.getLsbD_setWidth,getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp [hk]

theorem movAx_value (v : BitVec 16) (x : View) (q : Sample) :
    ((movAx v).eval x q).regs[0].setWidth 16 = v := by
  change (Vector.set x.regs 0 (mergeGPR 16 v x.regs[0]))[0].setWidth 16 = _
  simp [low]

theorem xorAx_value (x : View) (q : Sample) :
    (xorAx.eval x q).regs[0].setWidth 16 = 0 := by
  let ax := x.regs[0].setWidth 16
  change (Vector.set x.regs 0 (mergeGPR 16 (ax ^^^ ax) x.regs[0]))[0].setWidth 16 = _
  simp [low]

end Kernel.Proofs.Direct.PrepJoin.Selectors
