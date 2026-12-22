import Kernel.Proofs.PrepMapCompare

namespace Kernel.Proofs.Direct.DwordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Flags := Runtime.Array 32 Addr → BitVec 32 → StatusFlags

def loadFlags (am : AddrMode) (bytes : List UInt8) (k : Nat) (f : Flags) : Form where
  bytes := bytes
  book := record k .load (fun _ => false)
  guard x := Inside Inputs (x.ea am k) 4
  eval x _ :=
    let v := memLoad x.ram (x.ea am k) 32
    ⟨x.pc + BitVec.ofNat 64 k, x.regs, (f x.regs v).store x.flags, .none⟩

theorem loadFlags_ok (am : AddrMode) (bytes : List UInt8) (k : Nat) (f : Flags)
    (len : bytes.length = k)
    (run : ∀ [Bindings] [mm : MemoryModel Uart.Bus] [DataModel Uart.Bus] (s : BusCpu),
      IRQ.Armed s → BytesAt s s.RIP bytes → s.RIP.toNat + k ≤ mm.limit →
      DataReadable s (am.addrAt s k) 4 →
      X86.Machine.step s = some (.next (afterStep s k fun t =>
        writeFlagsOutputs (dataAccess t "load")
          (f t.GPR (memLoad t.external (am.addrAt s k) 32)) 0
          (BitVec.add s.RIP (BitVec.ofNat 64 k))))) :
    Verified (loadFlags am bytes k f) := by
  intro inst _ _ s h _ hc g
  have ea := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have low : s.RIP.toNat + bytes.length ≤ 2^30 := hc.low
  rw [len] at low
  have step := run s h.armed (encodedAt h hc) low (h.readable guard)
  let out := fun t : BusCpu => f t.GPR (memLoad t.external (am.addrAt s k) 32)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadFlags s k out 0
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  change (out s).store s.RFLAGS = _
  unfold out
  rw [BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1,ea]
  rfl

theorem loadFlags_local (am bytes k f) : Local (loadFlags am bytes k f) := by
  apply Form.local_of_mem
  intro x m h g
  refine ⟨g,fun _ => ?_⟩
  have rd := h.load (a := x.ea am k) (n := 32) g
  change Effect.mk (x.pc + BitVec.ofNat 64 k) x.regs
    ((f x.regs (memLoad m (x.ea am k) 32)).store x.flags) .none = _
  rw [rd]
  rfl

def imm32 (am : AddrMode) (v : BitVec 32) : Form :=
  loadFlags am (0x81 :: am.modrm 7 :: (am.tail ++ immBytes 32 v)) (6 + am.tail.length)
    fun _ val => cmpSpec val (v.signExtend 32)

theorem imm32_ok (am : AddrMode) (v : BitVec 32) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (imm32 am v) := by
  apply loadFlags_ok
  · simp; omega
  intro _ _ _ s h code low rd
  exact IRQ.Library.X86Proofs.cmp_m_imm32_step s h [] (by simp) (by simp)
    32 (.inr rfl) rfl rfl rfl rfl am hv (AddrContext.legacy _ am hx hb).toSeg v code low rd

theorem imm32_local (am v) : Local (imm32 am v) := loadFlags_local _ _ _ _

def imm8X (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Form :=
  loadFlags am (rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 v)) (4 + am.tail.length)
    fun _ val => cmpSpec val (v.signExtend 32)

theorem imm8X_ok (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (imm8X rex am v) := by
  apply loadFlags_ok
  · simp; omega
  intro _ _ _ s h code low rd
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m_imm8_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v code low
    (by rw [sc]; exact rd)
  simp only [sc] at step
  exact step

theorem imm8X_local (rex am v) : Local (imm8X rex am v) := loadFlags_local _ _ _ _

def regMem (r : BitVec 3) (am : AddrMode) : Form :=
  loadFlags am (0x3b :: am.modrm r :: am.tail) (2 + am.tail.length)
    fun regs val => cmpSpec (regs[gprIndex (gprNumber 0 0 r)].setWidth 32) val

theorem regMem_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (regMem r am) := by
  apply loadFlags_ok
  · simp; omega
  intro _ _ _ s h code low rd
  exact IRQ.Library.X86Proofs.cmp_r_m_step_data s h [] (by simp) (by simp)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy _ am hx hb).toSeg code low rd

theorem regMem_local (r am) : Local (regMem r am) := loadFlags_local _ _ _ _

def regMemX (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  loadFlags am (rex :: 0x3b :: am.modrm r :: am.tail) (3 + am.tail.length)
    fun regs val => cmpSpec (regs[gprIndex (Form.operandReg rex r)].setWidth 32) val

theorem regMemX_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (regMemX rex r am) := by
  apply loadFlags_ok
  · simp; omega
  intro _ _ _ s h code low rd
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_r_m_step_data s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) code low
    (by rw [sc]; exact rd)
  simp only [sc,Operand.read_reg32] at step
  exact step

theorem regMemX_local (rex r am) : Local (regMemX rex r am) := loadFlags_local _ _ _ _

def memRegX (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  loadFlags am (rex :: 0x39 :: am.modrm r :: am.tail) (3 + am.tail.length)
    fun regs val => cmpSpec val (regs[gprIndex (Form.operandReg rex r)].setWidth 32)

theorem memRegX_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (memRegX rex r am) := by
  apply loadFlags_ok
  · simp; omega
  intro _ _ _ s h code low rd
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) code low
    (by rw [sc]; exact rd)
  simp only [sc,Operand.read_reg32] at step
  exact step

theorem memRegX_local (rex r am) : Local (memRegX rex r am) := loadFlags_local _ _ _ _

end Kernel.Proofs.Direct.DwordCompare
