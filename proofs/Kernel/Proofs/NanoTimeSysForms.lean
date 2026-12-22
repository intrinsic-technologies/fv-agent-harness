import Kernel.Proofs.NanoTimeArithmetic
import Kernel.Proofs.NanoTimeLoad
import X86Proofs.Instructions.Mul.Generated.R.Step
import Kernel.Proofs.MoveWide
import X86Proofs.Instructions.Add.Generated.RM.Step

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.add_r_m_step_data
irq_rule X86Proofs.mul_r64_step

def addLoad64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x03 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let dst := operandReg rex r
    let out := addSpec (x.reg dst) (memLoad x.ram (x.ea am k) 64)
    ⟨x.pc+BitVec.ofNat 64 k,x.put dst out.1,out.2.store x.flags,.none⟩

theorem addLoad64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (addLoad64 rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 8 from g)
  have len : (addLoad64 rex r am).bytes.length = k := by
    simp [addLoad64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.add_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc,Operand.read_reg64] at step
  let dst := operandReg rex r
  let out := fun t : BusCpu =>
    addSpec ((project t).reg dst) (memLoad t.external (am.addrAt s k) 64)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadWriteOutputs s k dst out 0
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC a.ready _,?_,?_,rfl,.memory "load"⟩
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    change Vector.set s.GPR (gprIndex dst) (mergeGPR 64 (out s).1 s.GPR[gprIndex dst]) = _
    unfold out
    rw [mergeGPR_64,rd,ea]
    rfl
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    change (out s).2.store s.RFLAGS = _
    unfold out
    rw [rd,ea]
    rfl

theorem addLoad64_local (rex r am) : Local (addLoad64 rex r am) := by
  apply local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64) g
  refine ⟨g,fun _ => ?_⟩
  simp only [addLoad64,View.ea,View.reg,View.put] at rd ⊢
  rw [rd]

def mul64 (rex m : UInt8) : Form where
  bytes := [rex,0xf7,m]
  book := record 3 (.bits 4) (fun _ => false)
  guard := noGuard
  eval x q :=
    let out := mulSpec (fun i => oracleBit (oracleSkip q.oracle i))
      (x.reg 0) (x.reg (rmReg rex m))
    ⟨x.pc+3,Vector.set (x.put 0 out.1) (gprIndex 2) out.2.1,out.2.2.store x.flags,.none⟩

theorem mul64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (mul64 rex m) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.mul_r64_step s a rex m hr hm hu
    (encodedAt h hc) hc.low
  simp only [Operand.read_reg64] at step
  let out := fun t : BusCpu => mulSpec (fun i => oracleBit (oracleSkip t.oracle i))
    ((project t).reg 0) ((project t).reg (rmReg rex m))
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writePairOutputs s 3 0 2
    (fun t => (out t).1) (fun t => (out t).2.1) (fun t => (out t).2.2) 4 (BitVec.add s.RIP 3#64),
    advancePC a.ready _,?_,rfl,rfl,.same⟩
  let r := out (afterFetches (beforeFetch s) 4)
  let mid := Vector.set s.GPR (gprIndex 0) (mergeGPR 64 r.1 s.GPR[gprIndex 0])
  change Vector.set mid (gprIndex 2) (mergeGPR 64 r.2.1 mid[gprIndex 2]) = _
  rw [mergeGPR_64]
  unfold mid
  rw [mergeGPR_64]
  rfl

theorem mul64_local (rex m) : Local (mul64 rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Kernel.Proofs.Direct.Form
