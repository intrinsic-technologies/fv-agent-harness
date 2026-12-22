import Kernel.Proofs.ConsoleRunSample

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i j k n : Nat} {b₀ b a c : PlatformState} {o : StepObs} {op : Op}
  {u : Uart.Write} {report rest : List Uart.Write}

def Op.postLatch (op : Op) (old : UInt8) : UInt8 :=
  match op with
  | .setup p v => if p = Uart.page.base + 3 then UInt8.ofBitVec v &&& 0x80 else old
  | .send | .poll => old

def Unchanged (w : InitialWorld) (p : Addr) : Prop := Resume.StableByte w p ∧ ¬ UartMemory p

theorem Serviced.frame (h : Serviced op w e a c o) :
    Frame (Unchanged w) a.cpu.external c.cpu.external := by
  obtain ⟨t,iss,_,_⟩ := h.issued
  have mem := h.memory
  have ram : t.external.ram = (op.effect (input e a)).write.ram a.cpu.external := by
    rw [iss.raw.bus,Write.projection]; rfl
  rw [← ram] at mem
  exact (iss.frame.mono (fun _ hp => hp.2)).trans (mem.mono fun _ hp => hp.1.2)

theorem Serviced.latch (h : Serviced op w e a c o) :
    latchBit c.cpu.external = op.postLatch (latchBit a.cpu.external) := by
  have keep := latch_frame (h.memory.mono (fun p hp => (uart_stable h.ready.cpu.world p hp).2))
  rw [keep]
  let m := (input e a).external
  have store (p : Addr) (v : BitVec 8) :
      latchBit (memStore a.cpu.external p v) =
        if p = Uart.page.base + 3 then UInt8.ofBitVec v &&& 0x80 else latchBit a.cpu.external := by
    have h' := latch_write m p v
    rw [bus_store_ram] at h'
    exact h'
  cases op with
  | setup p v => exact store p v
  | send =>
    exact (store Uart.page.base (Op.byte (input e a))).trans
      (ite_eq_right (by decide : Uart.page.base ≠ Uart.page.base + 3))
  | poll => rfl

theorem Delayed.latch (h : Delayed w e sig i b k a) :
    latchBit (raiseSignal (sig k) a).cpu.external = latchBit b.cpu.external := by
  rw [(raised_fields (sig k) a).2.2.2.2.1]
  exact latch_frame (h.stable.mono (uart_stable h.ready.cpu.world))

theorem Delayed.writes (h : Delayed w e sig i b k a)
    (svc : Serviced op w e (raiseSignal (sig k) a) c o) :
    o.uartWrites = op.output (input e b) := by
  have regs : (raiseSignal (sig k) a).cpu.GPR = b.cpu.GPR :=
    (congrArg View.regs (view_raise (sig k) a)).trans h.matchView.regs
  have byte : Op.byte (input e (raiseSignal (sig k) a)) = Op.byte (input e b) :=
    congrArg (fun g => g[gprIndex 0].setWidth 8) regs
  have lcr : latchBit (input e (raiseSignal (sig k) a)).external.ram =
      latchBit (input e b).external.ram := h.latch
  rw [svc.writes]
  cases op <;> simp only [Op.output,uartEvent,byte,lcr]

structure Stored (w : InitialWorld) (op : Op) (b c : PlatformState) : Prop where
  pc : c.cpu.RIP = BitVec.add b.cpu.RIP (BitVec.ofNat 64 op.len)
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  latch : latchBit c.cpu.external = op.postLatch (latchBit b.cpu.external)
  frame : Frame (Unchanged w) b.cpu.external c.cpu.external

theorem Delayed.stored (h : Delayed w e sig i b k a)
    (svc : Serviced op w e (raiseSignal (sig k) a) c o)
    (event : op.output (input e b) = [u]) : Stored w op b c := by
  have keep := svc.frame
  rw [(raised_fields (sig k) a).2.2.2.2.1] at keep
  have hv := view_raise (sig k) a
  have pc : (raiseSignal (sig k) a).cpu.RIP = b.cpu.RIP :=
    (congrArg View.pc hv).trans h.matchView.pc
  have regs : (raiseSignal (sig k) a).cpu.GPR = b.cpu.GPR :=
    (congrArg View.regs hv).trans h.matchView.regs
  have flags : (raiseSignal (sig k) a).cpu.RFLAGS = b.cpu.RFLAGS :=
    (congrArg View.flags hv).trans h.matchView.flags
  refine ⟨?_,?_,?_,svc.latch.trans (congrArg op.postLatch h.latch),
    (h.stable.mono fun _ hp => hp.1).trans keep⟩
  · rw [← pc]
    cases op <;> exact svc.pc
  · cases op with
    | poll => cases event
    | setup | send => exact svc.regs.trans regs
  · cases op <;> exact svc.flags.trans flags

def Allowed (e : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState)
    (i : Nat) (b : PlatformState) (u : Uart.Write) : Prop :=
  (u.transmits = false ∧ (Writes (obsWith e sig b₀) i = [] →
    uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) i 0x40)) ∨
  (u.transmits = true ∧ b.cpu.RIP = KernelLinkMap.pinned.uartTxWritePc ∧
    uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) i 0x20)

structure Emitted (dest : Destination) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) (j : Nat) (report rest : List Uart.Write)
    (op : Op) (b : PlatformState) (n : Nat) (c : PlatformState) : Prop where
  position : Position w e sig b₀ n c
  cursor : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) j n report rest
  stored : Stored w op b c
  nonempty : Writes (obsWith e sig b₀) n ≠ []

theorem emit (he : EnvValid c6iMetalLayout e) (start : Position w e sig b₀ i b)
    (site : op.At (input e b))
    (cursor : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) j i report (u :: rest))
    (event : op.output (input e b) = [u]) (allowed : Allowed e sig b₀ i b u) :
    Resume.PlanCost e sig (Access dest w e sig b₀) 1 i b
      (Emitted dest w e sig b₀ j report rest op b) := by
  refine scheduled he start.ready start.map site (fun h => .inl h) ?_
  intro k a c o h svc
  obtain ⟨tr,lo,silent,prior,post⟩ := h.trace start svc
  have atK := cursor.through lo silent
  have actual : (obsWith e sig b₀ k).uartWrites = [u] := tr.observed ▸ (h.writes svc).trans event
  have ring : (traceWith e sig b₀ k).cpu.CPL = 0 :=
    tr.state ▸ (show a.cpu.CPL = 0 from h.ready.cpu.core.priv)
  refine ⟨.inr ⟨h.ready,⟨_,svc⟩,?_⟩,post,atK.emit actual,h.stored svc event,?_⟩
  · rcases allowed with ⟨ctrl,first⟩ | ⟨tx,pc,ready⟩
    · exact atK.control actual ctrl ring prior fun empty =>
        ready_through (first ((silent.writes lo).symm.trans empty)) lo silent
    · have ip : a.cpu.RIP = KernelLinkMap.pinned.uartTxWritePc := h.matchView.pc.trans pc
      exact atK.transmit actual tx ring prior (tr.state ▸ ip) (ready_through ready lo silent)
  · rw [Writes.succ,actual]
    simp

end Kernel.Proofs.Direct.Console
