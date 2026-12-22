import Kernel.Proofs.Retirement

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure CpuInput [Bindings] (s : BusCpu) : Prop where
  armed : IRQ.Armed s
  code : CodeImage s.external.ram
  present : Present s.external.ram

theorem CpuInput.readable [Bindings] {s : BusCpu} {a n} (h : CpuInput s)
    (ha : Inside Inputs a n) : DataReadable s a n :=
  ⟨ha.1,ha.2.1,fun i hi => h.present _ (ha.byte i hi)⟩

theorem CpuInput.writable [Bindings] {s : BusCpu} {a n} (h : CpuInput s)
    (ha : Inside Workspace a n) : DataWritable s a n :=
  ⟨ha.1,⟨ha.2.1,fun i hi => h.present _ (.inl (ha.byte i hi))⟩,
    ha.apart fun _ => Workspace.tables⟩

theorem CpuBoundary.cpuInput [Kernel.Proofs.NetworkConfig] {w e b} (hb : CpuBoundary w e b) (clear : ¬ Resume.Pending b) :
    letI : Bindings := bindAt e b
    CpuInput (input e b) := by
  letI : Bindings := bindAt e b
  exact ⟨hb.armed clear,hb.code.codeImage,hb.present⟩

def residue {σ : Type} (s : X86.State σ) : X86.State Unit :=
  {s with external := (), RIP := 0, GPR := Vector.replicate 32 0, RFLAGS := 0}

def eraseBus (s : BusCpu) : X86.State Unit := {s with external := ()}

inductive Use
  | pure | bits (count : Nat) | push | load | store
  | rmw (bits : Nat)
  | variableBits (count : Runtime.Array 32 Addr → Nat)

def record (len : Nat) (use : Use := .pure)
    (taken : Addr → Bool := fun _ => false) (s : X86.State Unit) : X86.State Unit :=
  let t := afterFetches (beforeFetch s) (len + 1)
  let u := match use with
    | .pure => t
    | .bits n => {t with oracle := oracleSkip t.oracle n}
    | .push => stackAccess t
    | .load => dataAccess t "load"
    | .store => dataAccess t "store"
    | .rmw n =>
      let r := dataAccess t "load"
      dataAccess {r with oracle := oracleSkip r.oracle n} "store"
    | .variableBits f => {t with oracle := oracleSkip t.oracle (f s.GPR)}
  residue {u with Branch_Taken := taken s.RFLAGS, Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 len)}

structure Sample where
  oracle : Runtime.Oracle
  tick : Addr

def sampleAt (s : BusCpu) (n : Nat) (tick : Addr) : Sample :=
  ⟨oracleSkip s.oracle (464 * (n + 1)),tick⟩

def ReadsTime (inst : Bindings) (tick : Addr) : Prop :=
  inst.timestamp (σ := Uart.Bus) = { call := pure tick }

structure Form where
  bytes : List UInt8
  book : X86.State Unit → X86.State Unit
  guard : View → Prop
  eval : View → Sample → Effect
  fp : ∀ (s : X86.State Unit) (m : Ram),
      VectorFpRegsEq {book s with external := m} {s with external := m} := by
    intro s m
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem record_fp (len : Nat) (use : Use) (f : Addr → Bool) (s : X86.State Unit) (m : Ram) :
    VectorFpRegsEq {record len use f s with external := m} {s with external := m} := by
  cases use <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace BootPair
variable {op : Form}

def TraceStable (op : Form) : Prop :=
  ∀ (z : X86.State Unit) (t : Events),
    op.book {z with traceEventsRev := z.traceEventsRev ++ t} =
      {op.book z with traceEventsRev := (op.book z).traceEventsRev ++ t}

theorem record_trace (len : Nat) (use : Use) (f : Addr → Bool)
    (z : X86.State Unit) (t : Events) :
    record len use f {z with traceEventsRev := z.traceEventsRev ++ t} =
      {record len use f z with traceEventsRev := (record len use f z).traceEventsRev ++ t} := by
  cases use <;> rfl

end BootPair

def Verified (op : Form) : Prop :=
  ∀ [inst : Bindings] (tick : Addr), ReadsTime inst tick →
    ∀ (s : BusCpu), CpuInput s → s.VMX_Operation_Mode = .Outside_VMX_Operation →
    Encoded s.RIP op.bytes → op.guard (project s) →
    let d := op.eval (project s) (sampleAt s op.bytes.length tick)
    d.write.allowed ∧ ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (eraseBus s) ∧ Realizes s t d

theorem Verified.issue [Kernel.Proofs.NetworkConfig] {w e b op} (v : Verified op) (hb : Boundary w e b)
    (clear : ¬ Resume.Pending b) (enc : Encoded b.cpu.RIP op.bytes) (g : op.guard (view b)) :
    Issues e b (op.eval (view b) (sampleAt (input e b) op.bytes.length b.tsc)) := by
  letI : Bindings := bindAt e b
  obtain ⟨hw,t,step,_,rt⟩ := v b.tsc rfl _ (hb.cpuInput clear) hb.vmx enc g
  exact ⟨hw,t,step,rt⟩

structure Instruction extends Form where
  proof : Verified toForm

def noGuard (_ : View) := True

def View.put (x : View) (r : BitVec 5) (v : Addr) :=
  Vector.set x.regs (gprIndex r) v

theorem advancePC {s : BusCpu} (q : IRQ.Quiet s) (next : Addr) :
    (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process» then next else s.RIP)
      = next := by rw [q.repeatClear,q.msr]; rfl

theorem merge64 (regs : Runtime.Array 32 Addr) (r : BitVec 5) (v : Addr) :
    Vector.set regs (gprIndex r) (mergeGPR 64 v regs[gprIndex r]) = Vector.set regs (gprIndex r) v := by
  rw [mergeGPR_64]

def shortReg (op : UInt8) := gprNumber 0 0 (opcodeReg op)
def rmReg (rex modrm : UInt8) := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
def srcReg (rex modrm : UInt8) := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)

def View.ea (x : View) (am : AddrMode) (len : Nat) : Addr :=
  let read := fun r : BitVec 4 => x.reg (r.setWidth 5)
  match am with
  | .base b d => read b + d.value
  | .sib b none _ d => read b + d.value
  | .sib b (some i) sc d => read b + (read i <<< sc.toNat) + d.value
  | .rip d => x.pc + BitVec.ofNat 64 len + d.signExtend 64
  | .abs none _ d => d.signExtend 64
  | .abs (some i) sc d => (read i <<< sc.toNat) + d.signExtend 64

theorem effective (s : BusCpu) (am : AddrMode) (k : Nat) :
    am.addrAt s k = (project s).ea am k := by
  cases am with
  | base b d => simp [AddrMode.addrAt,AddrMode.addr,AddrMode.reg64,View.ea,View.reg,project]
  | rip d => rfl
  | sib b i sc d => cases i <;> simp [AddrMode.addrAt,AddrMode.addr,AddrMode.reg64,View.ea,View.reg,project]
  | abs i sc d => cases i <;> simp [AddrMode.addrAt,AddrMode.addr,AddrMode.reg64,View.ea,View.reg,project]

theorem encodedAt [Bindings] {s : BusCpu} (h : CpuInput s) {bytes}
    (hc : Encoded s.RIP bytes) : BytesAt s s.RIP bytes :=
  hc.fetch h.code

theorem bus_write (m : Uart.Bus) (a : Addr) {n : Nat} (v : BitVec n) :
    memStore m a v = (Write.store a v).bus m := rfl

end Kernel.Proofs.Direct
