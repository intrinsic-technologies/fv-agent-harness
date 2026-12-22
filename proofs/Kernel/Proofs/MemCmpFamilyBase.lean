import Kernel.Proofs.DwordCompare
import Kernel.Proofs.ProcessRunGuard
import Kernel.Proofs.UserMapRunCmp
import Kernel.Proofs.WordCompare
import Kernel.Proofs.PrepParamsRules

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

def memCmp (c : PrepMap.Compare) : Form where
  bytes := c.bytes
  book := record c.bytes.length .load (fun _ => false)
  guard x := Inside Inputs (x.ea c.am c.bytes.length) (c.width / 8)
  eval x _ :=
    let a := x.ea c.am c.bytes.length
    let flags := c.flags x.regs (memLoad x.ram a c.width)
    ⟨x.pc + BitVec.ofNat 64 c.bytes.length,x.regs,flags.store x.flags,.none⟩

def MemCmpRun (c : PrepMap.Compare) : Prop :=
  ∀ [Bindings] [mm : MemoryModel Uart.Bus] [DataModel Uart.Bus] (s : BusCpu),
    IRQ.Armed s → BytesAt s s.RIP c.bytes →
    s.RIP.toNat + c.bytes.length ≤ mm.limit →
    DataReadable s (c.am.addrAt s c.bytes.length) (c.width / 8) →
    X86.Machine.step s = some (.next (afterStep s c.bytes.length fun t =>
      writeFlagsOutputs (dataAccess t "load")
        (c.flags t.GPR (memLoad t.external (c.am.addrAt s c.bytes.length) c.width)) 0
        (BitVec.add s.RIP (BitVec.ofNat 64 c.bytes.length))))

theorem MemCmpRun.bus {c : PrepMap.Compare} (run : MemCmpRun c) [Bindings]
    {s : BusCpu} (h : CpuInput s) (code : Encoded s.RIP c.bytes)
    (rd : DataReadable s ((project s).ea c.am c.bytes.length) (c.width / 8)) (q : Sample) :
    ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = (memCmp c).book (eraseBus s) ∧
      Realizes s t ((memCmp c).eval (project s) q) := by
  have ea := effective s c.am c.bytes.length
  rw [← ea] at rd
  have step := run s h.armed (encodedAt h code) code.low rd
  let out := fun t : BusCpu =>
    c.flags t.GPR (memLoad t.external (c.am.addrAt s c.bytes.length) c.width)
  refine ⟨_,step,rfl,fixedPart_afterStep_loadFlags s c.bytes.length out 0 _,
    advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  change (out s).store s.RFLAGS = _
  unfold out
  rw [BusMemory.load_ram s.external _ c.width rd.low,ea]
  rfl

theorem MemCmpRun.verified {c : PrepMap.Compare} (run : MemCmpRun c) : Verified (memCmp c) := by
  intro _ tick _ s h _ hc g
  exact ⟨trivial,run.bus h hc (h.readable g) (sampleAt s c.bytes.length tick)⟩

theorem memCmp_local (c : PrepMap.Compare) : Local (memCmp c) := by
  apply local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea c.am c.bytes.length) (n := c.width) g
  refine ⟨g,fun _ => ?_⟩
  change Effect.mk _ x.regs
    ((c.flags x.regs (memLoad m (x.ea c.am c.bytes.length) c.width)).store x.flags) .none = _
  rw [rd]; rfl

def memCmpByte (pre : List UInt8) (am : AddrMode) (v : BitVec 8) : PrepMap.Compare :=
  ⟨pre ++ 0x80 :: am.modrm 7 :: (am.tail ++ [UInt8.ofBitVec v]),am,8,
    fun _ byte => cmpSpec byte (v.signExtend 8)⟩

def cmpMem8Imm8 (am : AddrMode) (v : BitVec 8) : Form := memCmp (memCmpByte [] am v)

theorem cmpMem8Imm8_run (am : AddrMode) (v : BitVec 8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : MemCmpRun (memCmpByte [] am v) := by
  intro inst mm dm s h code low rd
  have len : (memCmpByte [] am v).bytes.length = 3 + am.tail.length := by
    simp [memCmpByte]; omega
  rw [len] at low rd ⊢
  simp only [memCmpByte,show (8 : Nat) / 8 = 1 by decide] at rd
  exact IRQ.Library.X86Proofs.cmp_m8_imm8_step s h [] (by simp) (by simp)
    rfl rfl rfl am hv (AddrContext.legacy _ am hx hb).toSeg (UInt8.ofBitVec v) code low rd

theorem cmpMem8Imm8_ok (am : AddrMode) (v : BitVec 8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (cmpMem8Imm8 am v) :=
  MemCmpRun.verified (c := memCmpByte [] am v) (cmpMem8Imm8_run am v hv hx hb)

theorem cmpMem8Imm8_local (am v) : Local (cmpMem8Imm8 am v) := memCmp_local _

def cmpMem8Imm8X (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Form :=
  memCmp (memCmpByte [rex] am v)

theorem cmpMem8Imm8X_run (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    MemCmpRun (memCmpByte [rex] am v) := by
  intro inst mm dm s h code low rd
  have len : (memCmpByte [rex] am v).bytes.length = 4 + am.tail.length := by
    simp [memCmpByte]; omega
  rw [len] at low rd ⊢
  simp only [memCmpByte,show (8 : Nat) / 8 = 1 by decide] at rd
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.cmp_m8_imm8_step s h [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) (UInt8.ofBitVec v) code low
    (by rw [sc]; exact rd)
  simp only [sc] at step
  exact step

theorem cmpMem8Imm8X_ok (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpMem8Imm8X rex am v) :=
  MemCmpRun.verified (c := memCmpByte [rex] am v) (cmpMem8Imm8X_run rex am v hr hv hx hb)

theorem cmpMem8Imm8X_local (rex am v) : Local (cmpMem8Imm8X rex am v) := memCmp_local _

abbrev cmpMem32Imm8 := ProcessRun.cmpDword

theorem cmpMem32Imm8_ok (am : AddrMode) (v : BitVec 8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Verified (cmpMem32Imm8 am v) :=
  ProcessRun.cmpDword_ok am v hv hx hb

theorem cmpMem32Imm8_local (am v) : Local (cmpMem32Imm8 am v) :=
  ProcessRun.cmpDword_local am v

abbrev cmpMem32Imm8X := DwordCompare.imm8X

theorem cmpMem32Imm8X_ok (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpMem32Imm8X rex am v) :=
  DwordCompare.imm8X_ok rex am v hr hv hx hb

theorem cmpMem32Imm8X_local (rex am v) : Local (cmpMem32Imm8X rex am v) :=
  DwordCompare.imm8X_local rex am v

abbrev cmpMem32Reg := UserMap.cmpMem32Reg

theorem cmpMem32Reg_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Verified (cmpMem32Reg r am) :=
  UserMap.cmpMem32Reg_ok r am hv hx hb

theorem cmpMem32Reg_local (r am) : Local (cmpMem32Reg r am) :=
  UserMap.cmpMem32Reg_local r am

abbrev cmpMem32RegX := DwordCompare.memRegX

theorem cmpMem32RegX_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpMem32RegX rex r am) :=
  DwordCompare.memRegX_ok rex r am hr hv hx hb

theorem cmpMem32RegX_local (rex r am) : Local (cmpMem32RegX rex r am) :=
  DwordCompare.memRegX_local rex r am

abbrev cmpMem16Imm8 := WordCompare.imm8

abbrev cmpMem16Imm8X := WordCompare.imm8X

abbrev cmpMem16Reg := WordCompare.memReg

theorem cmpMem16Reg_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Verified (cmpMem16Reg r am) :=
  WordCompare.memReg_ok r am hv hx hb

theorem cmpMem16Reg_local (r am) : Local (cmpMem16Reg r am) :=
  WordCompare.memReg_local r am

abbrev cmpRegMem16 := WordCompare.regMem

abbrev cmpRegMem32 := DwordCompare.regMem

theorem cmpRegMem32_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Verified (cmpRegMem32 r am) :=
  DwordCompare.regMem_ok r am hv hx hb

theorem cmpRegMem32_local (r am) : Local (cmpRegMem32 r am) :=
  DwordCompare.regMem_local r am

abbrev cmpRegMem32X := DwordCompare.regMemX

theorem cmpRegMem32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpRegMem32X rex r am) :=
  DwordCompare.regMemX_ok rex r am hr hv hx hb

theorem cmpRegMem32X_local (rex r am) : Local (cmpRegMem32X rex r am) :=
  DwordCompare.regMemX_local rex r am

abbrev cmpMem32Imm32 := DwordCompare.imm32

end Kernel.Proofs.Direct.Form
