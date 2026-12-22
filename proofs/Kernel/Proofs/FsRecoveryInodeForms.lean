import Kernel.Proofs.DirectExtra
import X86Proofs.Instructions.And.Generated.MR.Step
import X86Proofs.Instructions.Rol.Generated.Cl.Step

namespace Kernel.Proofs.Direct.FsRecovery.Inode
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7800000

irq_rule X86Proofs.rol_r64_cl_step
irq_rule X86Proofs.shr_r32_imm8_step
irq_rule X86Proofs.and_m_r_step

def shr32 (m v : UInt8) : Form :=
  let r := gprNumber 0 0 (modrmRm m)
  let c := shiftCount 32 v.toBitVec
  Form.alu [0xc1,m,v] r (shrOracleBits c) fun x q =>
    shrSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit q) (shrOracleAF q c)
      c ((x.reg r).setWidth 32)

theorem shr32_ok (m v : UInt8) (hm : modrmMod m = 3) (hu : modrmReg m = 5) :
    Verified (shr32 m v) := by
  apply Form.alu_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.shr_r32_imm8_step s h m v hm hu hc lo

def rolCL (rex m : UInt8) : Form where
  bytes := [rex,0xd3,m]
  book := record 3 (.variableBits fun regs =>
    rolOracleBits (shiftCount 64 (regs[1].setWidth 8))) (fun _ => false)
  guard := noGuard
  eval x sample :=
    let r := rmReg rex m
    let c := shiftCount 64 (x.regs[1].setWidth 8)
    let out := rolSpec (StatusFlags.ofRFLAGS x.flags) (oracleBit sample.oracle)
      c (x.reg r)
    ⟨x.pc+3,x.put r out.1,out.2.store x.flags,.none⟩

theorem rolCL_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (rolCL rex m) := by
  intro inst _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.rol_r64_cl_step s a rex m hr hm hu
    (encodedAt h hc) hc.low
  let r := rmReg rex m
  let c := shiftCount 64 ((Operand.reg 1 : Operand 8).read s)
  let out := fun t : BusCpu => rolSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    (oracleBit t.oracle) c ((Operand.reg r : Operand 64).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 3 r out (rolOracleBits c)
    (BitVec.add s.RIP 3#64),advancePC a.ready _,?_,?_,rfl,.same⟩
  · change Vector.set s.GPR (gprIndex r)
      (mergeGPR 64 (out (afterFetches (beforeFetch s) 4)).1 s.GPR[gprIndex r]) = _
    unfold out; rw [mergeGPR_64,Operand.read_reg64]; rfl
  · change (out (afterFetches (beforeFetch s) 4)).2.store s.RFLAGS = _
    unfold out; rw [Operand.read_reg64]; rfl

def andMem64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x21 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) (.rmw 1) (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 8
  eval x q :=
    let k := 3+am.tail.length
    let a := x.ea am k
    let out := andSpec (oracleBit (oracleSkip q.oracle 464)) (memLoad x.ram a 64)
      (x.reg (Form.operandReg rex r))
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem andMem64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (andMem64 rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 8 from g)
  have len : (andMem64 rex r am).bytes.length = k := by
    simp [andMem64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.and_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
    (by rw [sc]; exact (h.writable guard).mem)
  simp only [sc] at step
  let addr := am.addrAt s k
  let out := fun t : BusCpu => andSpec (oracleBit (dataAccess t "load").oracle)
    ((Operand.mem addr : Operand 64).read t) ((Operand.reg (Form.operandReg rex r) : Operand 64).read t)
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 1 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    let Q := oracleBit (oracleSkip (oracleSkip s.oracle (464 * (k + 1))) 464)
    change (andSpec Q (memLoad s.external (am.addrAt s k) 64)
      ((Operand.reg (Form.operandReg rex r) : Operand 64).read s)).2.store s.RFLAGS = _
    rw [rd,ea,Operand.read_reg64,len]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 1 _) ?_
    apply Eq.trans (bus_write _ _ _)
    have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    let Q := oracleBit (oracleSkip (oracleSkip s.oracle (464 * (k + 1))) 464)
    change (Write.store (am.addrAt s k) (andSpec Q (memLoad s.external (am.addrAt s k) 64)
      ((Operand.reg (Form.operandReg rex r) : Operand 64).read s)).1).bus s.external = _
    rw [rd,ea,Operand.read_reg64,len]; rfl

theorem andMem64_local (rex r am) : Local (andMem64 rex r am) := by
  apply Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (3+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64) (guard.mono fun _ => .inl)
  refine ⟨g,fun _ => ?_⟩
  simp only [andMem64]
  erw [rd]; rfl

def storeImm8 (am : AddrMode) (v : BitVec 8) : Form where
  bytes := 0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 v)
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 1
  eval x _ :=
    let k := 3+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 8)⟩

theorem storeImm8_ok (am : AddrMode) (v : BitVec 8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Verified (storeImm8 am v) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 1 from g)
  have len : (storeImm8 am v).bytes.length = k := by simp [storeImm8,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m8_imm8_prefix_step s a [] (by simp) (by decide)
    rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 8)).bus s.external = _
  rw [ea]; rfl

theorem storeImm8_local (am v) : Local (storeImm8 am v) :=
  Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Kernel.Proofs.Direct.FsRecovery.Inode
