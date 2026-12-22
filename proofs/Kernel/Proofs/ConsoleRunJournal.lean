import Kernel.Proofs.ConsoleRunSites

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

def latchBit (m : Ram) : UInt8 := (peek m (Uart.page.base + 3)).getD 0 &&& 0x80

def uartEvent (m : Ram) (a : Addr) (v : BitVec 8) : Uart.Write :=
  ⟨a.toNat - Uart.page.base.toNat,UInt8.ofBitVec v,a == Uart.page.base && latchBit m == 0⟩

theorem write_events (m : Uart.Bus) (a : Addr) (v : BitVec 8) (hu : UartMemory a) :
    (memStore m a v).writesRev = uartEvent m.ram a v :: m.writesRev ∧
    (memStore m a v).storesRev = (a,UInt8.ofBitVec v) :: m.storesRev := by
  rw [BusMemory.write_byte]
  simp only [PhysicalMemory.write]
  split
  · exact ⟨rfl,rfl⟩
  · rename_i miss
    exact (miss (by simp only [Bool.and_eq_true,decide_eq_true_eq]; exact hu)).elim

theorem latch_write (m : Uart.Bus) (a : Addr) (v : BitVec 8) :
    latchBit (memStore m a v).ram =
      if a = Uart.page.base + 3 then UInt8.ofBitVec v &&& 0x80 else latchBit m.ram := by
  unfold latchBit
  rw [BusMemory.write_byte,(bus_put _ _ _).1,peek_write]
  split <;> rfl

theorem latch_frame {m n : Ram} (h : Frame UartMemory m n) :
    latchBit n = latchBit m := by
  unfold latchBit
  rw [h _ (by unfold UartMemory; decide)]

inductive Op where
  | setup (a : Addr) (v : BitVec 8)
  | send
  | poll

namespace Op

def At (op : Op) (s : BusCpu) : Prop :=
  match op with
  | .setup a v => Setup s.RIP a v ∧ (project s).reg 13 = 0xea600003
  | .send => s.RIP = KernelLinkMap.pinned.uartTxWritePc ∧ (project s).reg 13 = 0xea600003
  | .poll => s.RIP = KernelLinkMap.pinned.uartStatusPollPc ∧ regRdx s = statusPort

def len : Op → Nat
  | .setup .. => 5
  | .send | .poll => 4

def usage : Op → Use
  | .setup .. | .send => .store
  | .poll => .load

def byte (s : BusCpu) : BitVec 8 := ((project s).reg 0).setWidth 8

def effect (op : Op) (s : BusCpu) : Effect :=
  match op with
  | .setup a v => writeByte (project s) 5 a v
  | .send => writeByte (project s) 4 Uart.page.base (byte s)
  | .poll => readStatus (project s) s.external.status

def output (op : Op) (s : BusCpu) : List Uart.Write :=
  match op with
  | .setup a v => [uartEvent s.external.ram a v]
  | .send => [uartEvent s.external.ram Uart.page.base (byte s)]
  | .poll => []

def stores (op : Op) (s : BusCpu) : List (Addr × UInt8) :=
  match op with
  | .setup a v => [(a,UInt8.ofBitVec v)]
  | .send => [(Uart.page.base,UInt8.ofBitVec (byte s))]
  | .poll => []

variable {s t : BusCpu} {op : Op}

theorem At.run [Bindings] (h : op.At s) (cpu : CpuInput s) (map : Mapped s) :
    Executed s op.len op.usage (op.effect s) := by
  cases op with
  | setup a v => exact Setup.run h.1 cpu map h.2
  | send => exact transmit_run cpu map h.1 h.2
  | poll => exact poll_run cpu map h.1 h.2

theorem At.journal (h : op.At s) (raw : Realizes s t (op.effect s)) :
    t.external.writesRev = op.output s ++ s.external.writesRev ∧
    t.external.storesRev = op.stores s ++ s.external.storesRev := by
  rw [raw.bus]
  cases op with
  | setup a v => exact write_events s.external a v (Setup.uart h.1)
  | send => exact write_events s.external Uart.page.base (byte s) (by unfold UartMemory; decide)
  | poll => exact ⟨rfl,rfl⟩

theorem At.frame (h : op.At s) (raw : Realizes s t (op.effect s)) :
    Frame (fun p => ¬ UartMemory p) s.external.ram t.external.ram := by
  rw [raw.bus]
  have store (a : Addr) (v : BitVec 8) (hu : UartMemory a) :
      Frame (fun p => ¬ UartMemory p) s.external.ram (memStore s.external a v).ram := by
    rw [BusMemory.write_byte,(bus_put _ _ _).1]
    exact Frame.write _ _ _ (fun no => no hu)
  cases op with
  | setup a v => exact store a v (Setup.uart h.1)
  | send => exact store Uart.page.base (byte s) (by unfold UartMemory; decide)
  | poll => exact .refl _

theorem backed_of_raw (raw : Realizes s t (op.effect s))
    (back : Backed s.external.ram) : Backed t.external.ram := by
  rw [raw.bus,Write.projection]
  cases (op.effect s).write with
  | none => exact back
  | store a v => exact fun p hp => memStore_isSome _ a v p (back p hp)

theorem At.alternate (h : op.At s) (other : Uart.Bus) (status : other.status = s.external.status)
    (same : Frame UartMemory s.external.ram other.ram) :
    let u := {s with external := other}
    op.At u ∧ op.effect u = op.effect s ∧ op.output u = op.output s ∧ op.stores u = op.stores s := by
  have lcr := latch_frame same
  cases op with
  | setup a v =>
    refine ⟨h,rfl,?_,rfl⟩
    simp only [output,uartEvent,lcr]
  | send =>
    refine ⟨h,rfl,?_,rfl⟩
    simp only [output,uartEvent,lcr]
    rfl
  | poll =>
    refine ⟨h,?_,rfl,rfl⟩
    change readStatus (project s) other.status = _
    rw [status]; rfl

end Op

end Kernel.Proofs.Direct.Console
