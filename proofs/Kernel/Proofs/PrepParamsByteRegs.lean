import Kernel.Proofs.PrepParamsRules
import X86Proofs.Instructions.And.Generated.R8.Step

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

irq_rule X86Proofs.and_r8_r8_rex_step

def regView {σ : Type} (s : X86.State σ) (m : Ram) : View :=
  ⟨s.RIP,s.GPR,s.RFLAGS,m⟩

def RegStep (op : Form) : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [tr : Translate_Linear_To_Physical.Semantics σ]
    [ev : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    (s : X86.State σ) (m : Ram) (tick : Addr), IRQ.Armed s → BytesAt s s.RIP op.bytes →
    s.RIP.toNat + op.bytes.length ≤ memoryLimit σ →
    let d := op.eval (regView s m) ⟨oracleSkip s.oracle (464 * (op.bytes.length + 1)),tick⟩
    d.write = .none ∧ ∃ t : X86.State σ, X86.Machine.step s tr ev = some (.next t) ∧
      residue t = op.book {s with external := ()} ∧ fixedPart t = fixedPart s ∧
      t.RIP = d.pc ∧ t.GPR = d.regs ∧ t.RFLAGS = d.flags ∧ t.external = s.external ∧
      t.traceEventsRev = s.traceEventsRev

open scoped X86.Machine.Hardware in
theorem RegStep.direct {op : Form} (h : RegStep op) : Verified op := by
  intro _ tick _ s hs _ code _
  obtain ⟨nw,t,step,book,fixed,pc,regs,flags,mem,trace⟩ :=
    h s s.external.ram tick hs.armed (encodedAt hs code) code.low
  refine ⟨?_,t,step,book,fixed,pc,regs,flags,?_,?_⟩
  · change (op.eval (regView s s.external.ram) ⟨_,tick⟩).write.allowed
    rw [nw]; trivial
  · change t.external = (op.eval (regView s s.external.ram) ⟨_,tick⟩).write.bus s.external
    rw [nw]; exact mem
  · rw [trace]; exact .same

private theorem advance {σ : Type} {s : X86.State σ} (q : IRQ.Quiet s) (next : Addr) :
    (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process» then next else s.RIP)
      = next := by rw [q.repeatClear,q.msr]; rfl

variable {bs : List UInt8} {r : BitVec 5} {bits : Nat}

theorem flagRaw {f : View → Runtime.Oracle → StatusFlags}
    (step : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
      [tr : Translate_Linear_To_Physical.Semantics σ]
      [ev : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
      (s : X86.State σ) (m : Ram), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ memoryLimit σ →
      X86.Machine.step s tr ev = some (.next (afterStep s bs.length fun t =>
        writeFlagsOutputs t (f (regView t m) t.oracle) bits
          (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    RegStep (Form.flagOp bs bits f) := by
  intro _ _ _ _ _ _ s m _ h hc lo
  exact ⟨rfl,_,step s m h hc lo,rfl,
    fixedPart_afterStep_writeFlagsOutputs s bs.length (fun t => f (regView t m) t.oracle) bits _,
    advance h.ready _,rfl,rfl,rfl,rfl⟩

def byteWrite {n : Nat} (bs : List UInt8) (r : BitVec 5) (f : View → BitVec n) : Form where
  bytes := bs
  book := record bs.length .pure (fun _ => false)
  guard := noGuard
  eval x _ :=
    ⟨x.pc + BitVec.ofNat 64 bs.length,x.put r (mergeGPR n (f x) (x.reg r)),x.flags,.none⟩

theorem writeRaw {n : Nat} {f : View → BitVec n}
    (step : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
      [tr : Translate_Linear_To_Physical.Semantics σ]
      [ev : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
      (s : X86.State σ) (m : Ram), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ memoryLimit σ →
      X86.Machine.step s tr ev = some (.next (afterStep s bs.length fun t =>
        writeResult t (.reg r) (f (regView s m)) (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    RegStep (byteWrite bs r f) := by
  intro _ _ _ _ _ _ s m _ h hc lo
  exact ⟨rfl,_,step s m h hc lo,rfl,rfl,advance h.ready _,rfl,rfl,rfl,rfl⟩

def byteAlu (bs : List UInt8) (r : BitVec 5) (bits : Nat)
    (f : View → Runtime.Oracle → BitVec 8 × StatusFlags) : Form where
  bytes := bs
  book := record bs.length (.bits bits) (fun _ => false)
  guard := noGuard
  eval x q :=
    let out := f x q.oracle
    ⟨x.pc + BitVec.ofNat 64 bs.length,x.put r (mergeGPR 8 out.1 (x.reg r)),out.2.store x.flags,.none⟩

theorem aluRaw {f : View → Runtime.Oracle → BitVec 8 × StatusFlags}
    (step : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
      [tr : Translate_Linear_To_Physical.Semantics σ]
      [ev : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
      (s : X86.State σ) (m : Ram), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ memoryLimit σ →
      X86.Machine.step s tr ev = some (.next (afterStep s bs.length fun t =>
        writeOutputs t (.reg r) (f (regView t m) t.oracle) bits
          (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    RegStep (byteAlu bs r bits f) := by
  intro _ _ _ _ _ _ s m _ h hc lo
  exact ⟨rfl,_,step s m h hc lo,rfl,
    fixedPart_afterStep_writeOutputs s bs.length r (fun t => f (regView t m) t.oracle) bits _,
    advance h.ready _,rfl,rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.PrepParams
namespace Kernel.Proofs.Direct.PrepCert.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.PrepParams
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def cmpByte (m : UInt8) (v : BitVec 8) : Form :=
  Direct.Form.flagOp (0x80 :: m :: immBytes 8 v) 0 fun x _ =>
    cmpSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 8) (v.signExtend 8)

theorem cmpByte_raw (m : UInt8) (v : BitVec 8) (hm : modrmMod m = 3)
    (hu : modrmReg m = 7) (hl : (modrmRm m).toNat < 4) : RegStep (cmpByte m v) := by
  apply flagRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.cmp_r8_imm8_step s h m v hm hu hl hc lo

def cmpByteX (rex m : UInt8) (v : BitVec 8) : Form :=
  Direct.Form.flagOp (rex :: 0x80 :: m :: immBytes 8 v) 0 fun x _ =>
    cmpSpec ((x.reg (rmReg rex m)).setWidth 8) (v.signExtend 8)

theorem cmpByteX_raw (rex m : UInt8) (v : BitVec 8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : RegStep (cmpByteX rex m v) := by
  apply flagRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.cmp_r8_imm8_rex_step s h rex m v hr hm hu hc lo

def cmpBytesX (rex m : UInt8) : Form :=
  Direct.Form.flagOp [rex,0x38,m] 0 fun x _ =>
    cmpSpec ((x.reg (rmReg rex m)).setWidth 8) ((x.reg (srcReg rex m)).setWidth 8)

theorem cmpBytesX_raw (rex m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : RegStep (cmpBytesX rex m) := by
  apply flagRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.cmp_r8_r8_rex_step s h rex m hr hm hc lo

def testBytes (m : UInt8) : Form :=
  Direct.Form.flagOp [0x84,m] 1 fun x q => testSpec (oracleBit q)
    ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 8) ((x.reg (gprNumber 0 0 (modrmReg m))).setWidth 8)

theorem testBytes_raw (m : UInt8) (hm : modrmMod m = 3)
    (hs : (modrmReg m).toNat < 4) (hd : (modrmRm m).toNat < 4) : RegStep (testBytes m) := by
  apply flagRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.test_r8_r8_step s h m hm hs hd hc lo

def testBytesX (rex m : UInt8) : Form :=
  Direct.Form.flagOp [rex,0x84,m] 1 fun x q => testSpec (oracleBit q)
    ((x.reg (rmReg rex m)).setWidth 8) ((x.reg (srcReg rex m)).setWidth 8)

theorem testBytesX_raw (rex m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : RegStep (testBytesX rex m) := by
  apply flagRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.test_r8_r8_rex_step s h rex m hr hm hc lo

def testByteX (rex m : UInt8) (v : BitVec 8) : Form :=
  Direct.Form.flagOp (rex :: 0xf6 :: m :: immBytes 8 v) 1 fun x q =>
    testSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 8) (v.signExtend 8)

theorem testByteX_raw (rex m : UInt8) (v : BitVec 8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : RegStep (testByteX rex m v) := by
  apply flagRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.test_r8_imm8_step s h rex m v hr hm hu hc lo

def addByte (m : UInt8) (v : BitVec 8) : Form :=
  byteAlu (0x80 :: m :: immBytes 8 v) (gprNumber 0 0 (modrmRm m)) 0 fun x _ =>
    addSpec ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 8) (v.signExtend 8)

theorem addByte_raw (m : UInt8) (v : BitVec 8) (hm : modrmMod m = 3)
    (hu : modrmReg m = 0) (hl : (modrmRm m).toNat < 4) : RegStep (addByte m v) := by
  apply aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.add_r8_imm8_step s h m v hm hu hl hc lo

def andBytesX (rex m : UInt8) : Form :=
  byteAlu [rex,0x20,m] (rmReg rex m) 1 fun x q => andSpec (oracleBit q)
    ((x.reg (rmReg rex m)).setWidth 8) ((x.reg (srcReg rex m)).setWidth 8)

theorem andBytesX_raw (rex m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : RegStep (andBytesX rex m) := by
  apply aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.and_r8_r8_rex_step s h rex m hr hm hc lo

def setByte (cc : BitVec 4) (m : UInt8) : Form :=
  byteWrite [0x0f,setccOpcode cc,m] (gprNumber 0 0 (modrmRm m)) fun x =>
    setccSpec (condHolds cc (StatusFlags.ofRFLAGS x.flags))

theorem setByte_raw (cc : BitVec 4) (m : UInt8) (hm : modrmMod m = 3)
    (hl : (gprNumber 0 0 (modrmRm m)).toNat < 4) : RegStep (setByte cc m) := by
  apply writeRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.setcc_r8_step s h [] (by simp) (by decide) rfl rfl cc m hm (.inr hl) hc lo

def setByteX (rex : UInt8) (cc : BitVec 4) (m : UInt8) : Form :=
  byteWrite [rex,0x0f,setccOpcode cc,m] (rmReg rex m) fun x =>
    setccSpec (condHolds cc (StatusFlags.ofRFLAGS x.flags))

theorem setByteX_raw (rex : UInt8) (cc : BitVec 4) (m : UInt8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : RegStep (setByteX rex cc m) := by
  apply writeRaw
  intro _ _ _ _ _ _ s _ h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.setcc_r8_step s h [rex] (by simpa using hr.scanPrefix)
    (by simp) (by rw [sc]; rfl) (by rw [sc]; rfl) cc m hm (by rw [sc]; exact .inl rfl) hc lo
  simp only [sc] at step
  exact step

def immByte (op : UInt8) (v : BitVec 8) : Form :=
  byteWrite (op :: immBytes 8 v) (shortReg op) fun _ => v

theorem immByte_raw (op : UInt8) (v : BitVec 8)
    (hop : op ∈ [0xb0,0xb1,0xb2,0xb3,0xb4,0xb5,0xb6,0xb7]) (hl : (shortReg op).toNat < 4) :
    RegStep (immByte op v) := by
  apply writeRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.mov_r8_imm8_step s h [] (by simp) (by decide) rfl rfl op hop (.inr hl) v hc lo

def immByteX (rex op : UInt8) (v : BitVec 8) : Form :=
  byteWrite (rex :: op :: immBytes 8 v) (Direct.Form.extendedReg rex op) fun _ => v

theorem immByteX_raw (rex op : UInt8) (v : BitVec 8) (hr : RexPrefix rex.toBitVec)
    (hop : op ∈ [0xb0,0xb1,0xb2,0xb3,0xb4,0xb5,0xb6,0xb7]) :
    RegStep (immByteX rex op v) := by
  apply writeRaw
  intro _ _ _ _ _ _ s _ h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.mov_r8_imm8_step s h [rex] (by simpa using hr.scanPrefix)
    (by simp) (by rw [sc]; rfl) (by rw [sc]; rfl) op hop (by rw [sc]; exact .inl rfl) v hc lo
  simp only [sc] at step
  exact step

def extendByte (m : UInt8) : Form :=
  byteWrite [0x0f,0xb6,m] (gprNumber 0 0 (modrmReg m)) fun x =>
    ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 8).setWidth 32

theorem extendByte_raw (m : UInt8) (hm : modrmMod m = 3)
    (hl : (gprNumber 0 0 (modrmRm m)).toNat < 4) : RegStep (extendByte m) := by
  apply writeRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.movzx_r_r8_step s h [] (by simp) (by decide) 32 (.inr rfl)
    rfl rfl rfl m hm (.inr hl) hc lo

end Kernel.Proofs.Direct.PrepCert.Form
