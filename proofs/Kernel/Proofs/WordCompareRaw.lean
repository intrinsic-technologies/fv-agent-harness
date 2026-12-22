import Kernel.Proofs.PrepMapCompare

namespace Kernel.Proofs.Direct.WordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

irq_rule X86Proofs.cmp_m16_imm8_step
irq_rule X86Proofs.cmp_m16_r16_step
irq_rule X86Proofs.cmp_r16_m16_step_data

structure Op where
  bytes : List UInt8
  am : AddrMode
  flags : Runtime.Array 32 Addr → BitVec 16 → StatusFlags

def Op.Raw (op : Op) : Prop :=
  ∀ [Bindings] [mm : MemoryModel Uart.Bus] [DataModel Uart.Bus] (s : BusCpu),
    IRQ.Armed s → BytesAt s s.RIP op.bytes →
    s.RIP.toNat + op.bytes.length ≤ mm.limit →
    DataReadable s (op.am.addrAt s op.bytes.length) 2 →
    X86.Machine.step s = some (.next (afterStep s op.bytes.length fun t =>
      writeFlagsOutputs (dataAccess t "load")
        (op.flags t.GPR (memLoad t.external (op.am.addrAt s op.bytes.length) 16)) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 op.bytes.length))))

def Op.imm8 (am : AddrMode) (v : BitVec 8) : Op :=
  ⟨0x66 :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 v),am,
    fun _ word => cmpSpec word (v.signExtend 16)⟩

theorem imm8_raw (am : AddrMode) (v : BitVec 8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : (Op.imm8 am v).Raw := by
  intro _ _ _ s h bytes lo rd
  have len : (Op.imm8 am v).bytes.length = 4 + am.tail.length := by
    simp [Op.imm8]; omega
  rw [len] at lo rd ⊢
  exact IRQ.Library.X86Proofs.cmp_m16_imm8_step s h [0x66]
    (by simpa using scanPrefix_66) (by simp) rfl rfl rfl rfl am hv
    (AddrContext.osz _ am hx hb).toSeg v bytes lo rd

def Op.imm8X (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Op :=
  ⟨0x66 :: rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 v),am,
    fun _ word => cmpSpec word (v.signExtend 16)⟩

theorem imm8X_raw (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    (Op.imm8X rex am v).Raw := by
  intro _ _ _ s h bytes lo rd
  have len : (Op.imm8X rex am v).bytes.length = 5 + am.tail.length := by
    simp [Op.imm8X]; omega
  rw [len] at lo rd ⊢
  have sc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m16_imm8_step s h [0x66,rex]
    (by simp [scanPrefix_66,hr.rexPrefix.scanPrefix]) (by simp)
    (by rw [sc]; exact hr.operand_size_osz s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg) v bytes lo
    (by rw [sc]; exact rd)
  simp only [sc] at step
  exact step

def Op.memReg (r : BitVec 3) (am : AddrMode) : Op :=
  ⟨0x66 :: 0x39 :: am.modrm r :: am.tail,am,
    fun regs word => cmpSpec word (regs[gprIndex (gprNumber 0 0 r)].setWidth 16)⟩

theorem memReg_raw (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : (Op.memReg r am).Raw := by
  intro _ _ _ s h bytes lo rd
  have len : (Op.memReg r am).bytes.length = 3 + am.tail.length := by
    simp [Op.memReg]; omega
  rw [len] at lo rd ⊢
  exact IRQ.Library.X86Proofs.cmp_m16_r16_step s h [0x66]
    (by simpa using scanPrefix_66) (by simp) rfl rfl rfl rfl r am hv
    (AddrContext.osz _ am hx hb).toSeg bytes lo rd

def Op.regMem (r : BitVec 3) (am : AddrMode) : Op :=
  ⟨0x66 :: 0x3b :: am.modrm r :: am.tail,am,
    fun regs word => cmpSpec (regs[gprIndex (gprNumber 0 0 r)].setWidth 16) word⟩

theorem regMem_raw (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : (Op.regMem r am).Raw := by
  intro _ _ _ s h bytes lo rd
  have len : (Op.regMem r am).bytes.length = 3 + am.tail.length := by
    simp [Op.regMem]; omega
  rw [len] at lo rd ⊢
  exact IRQ.Library.X86Proofs.cmp_r16_m16_step_data s h [0x66]
    (by simpa using scanPrefix_66) (by simp) rfl rfl rfl rfl r am hv
    (AddrContext.osz _ am hx hb).toSeg bytes lo rd

def Op.form (op : Op) : Form where
  bytes := op.bytes
  book := record op.bytes.length .load (fun _ => false)
  guard x := Inside Inputs (x.ea op.am op.bytes.length) 2
  eval x _ :=
    let a := x.ea op.am op.bytes.length
    ⟨x.pc + BitVec.ofNat 64 op.bytes.length, x.regs,
      (op.flags x.regs (memLoad x.ram a 16)).store x.flags, .none⟩

theorem Op.Raw.bus {op : Op} (raw : op.Raw) [Bindings] {s : BusCpu} (h : CpuInput s)
    (hc : Encoded s.RIP op.bytes)
    (rd : DataReadable s ((project s).ea op.am op.bytes.length) 2) (q : Sample) :
    ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = op.form.book (eraseBus s) ∧ Realizes s t (op.form.eval (project s) q) := by
  have ea := effective s op.am op.bytes.length
  rw [← ea] at rd
  have step := raw s h.armed (encodedAt h hc) hc.low rd
  refine ⟨_,step,rfl,?_,advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
      beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · have val := BusMemory.load_ram s.external (op.am.addrAt s op.bytes.length) 16 rd.low
    change (op.flags s.GPR (memLoad s.external (op.am.addrAt s op.bytes.length) 16)).store
      s.RFLAGS = _
    rw [val,ea]; rfl

theorem Op.Raw.verified {op : Op} (raw : op.Raw) : Verified op.form := by
  intro inst tick _ s h _ hc g
  exact ⟨trivial,raw.bus h hc (h.readable g) (sampleAt s op.bytes.length tick)⟩

theorem Op.stable (op : Op) : Local op.form := by
  apply Form.local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea op.am op.bytes.length) (n := 16) g
  refine ⟨g,fun _ => ?_⟩
  simp only [Op.form]
  erw [rd]

end Kernel.Proofs.Direct.WordCompare
