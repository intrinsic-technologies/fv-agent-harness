import Kernel.Proofs.BootContinuationDevice
import Kernel.Proofs.ConsoleRunSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {y : PlatformState}
  {q : BusCpu} {sig : SignalSchedule} {k : Nat} {a : Addr} {v : BitVec 8}

omit [Kernel.Proofs.NetworkConfig] in
theorem DeviceInput.uart [Bindings] (h : DeviceInput w y q) (pre : Console.Mapped (input e y)) :
    Console.Mapped q :=
  ⟨h.root.trans pre.root,h.boot pre.boot,h.slots pre.slots,
    fun p hp => h.backed p (uartDeclared hp) (pre.page p hp)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DeclaredWrite.uart (hp : UartMemory a) (v : BitVec 8) :
    DeclaredWrite w (.store a v) := by
  intro i hi
  rw [show i = 0 by omega,show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  exact uartDeclared hp

omit [Kernel.Proofs.NetworkConfig] in
private theorem writeEq {x z : View} (m : Matches x z) (len : Nat) (a : Addr) (v : BitVec 8) :
    Console.writeByte z len a v = Console.writeByte x len a v := by
  unfold Console.writeByte
  rw [m.pc,m.regs,m.flags]

omit [Kernel.Proofs.NetworkConfig] in
private theorem readEq {x z : View} (m : Matches x z) (st : UInt8) :
    Console.readStatus z st = Console.readStatus x st := by
  unfold Console.readStatus View.put
  rw [m.pc,m.regs,m.flags]

omit [Kernel.Proofs.NetworkConfig] in
private theorem regEq {x z : View} (m : Matches x z) (r : BitVec 5) : z.reg r = x.reg r := by
  unfold View.reg
  rw [m.regs]

omit [Kernel.Proofs.NetworkConfig] in
theorem DeviceIssue.uartSetup (mapped : Console.Mapped (input e y))
    (site : Console.Setup y.cpu.RIP a v) (base : (view y).reg 13 = 0xea600003) :
    DeviceIssue w y (record 5 .store) := by
  intro _
  refine ⟨Console.writeByte (view y) 5 a v,DeclaredWrite.uart site.uart v,?_⟩
  intro inst q h _
  have ip : q.RIP = y.cpu.RIP := h.viewEq.pc
  have run := Console.Setup.run (s := q) (ip.symm ▸ site) h.cpu (h.uart mapped)
    ((regEq h.viewEq 13).trans base)
  rw [writeEq h.viewEq] at run
  exact run

omit [Kernel.Proofs.NetworkConfig] in
theorem DeviceIssue.uartTransmit (mapped : Console.Mapped (input e y))
    (site : y.cpu.RIP = KernelLinkMap.pinned.uartTxWritePc)
    (base : (view y).reg 13 = 0xea600003) :
    DeviceIssue w y (record 4 .store) := by
  intro _
  refine ⟨Console.writeByte (view y) 4 Uart.page.base (((view y).reg 0).setWidth 8),
    DeclaredWrite.uart (by unfold UartMemory; decide) _,?_⟩
  intro inst q h _
  have run := Console.transmit_run h.cpu (h.uart mapped) (h.viewEq.pc.trans site)
    ((regEq h.viewEq 13).trans base)
  rw [regEq h.viewEq 0,writeEq h.viewEq] at run
  exact run

omit [Kernel.Proofs.NetworkConfig] in
theorem DeviceIssue.uartPoll (mapped : Console.Mapped (input e y))
    (site : y.cpu.RIP = KernelLinkMap.pinned.uartStatusPollPc)
    (port : regRdx y.cpu = statusPort) :
    DeviceIssue w y (record 4 .load) := by
  intro st
  refine ⟨Console.readStatus (view y) st,trivial,?_⟩
  intro inst q h eq
  have regs : q.GPR = y.cpu.GPR := h.viewEq.regs
  have rd : regRdx q = statusPort := by unfold regRdx; rw [regs]; exact port
  have run := Console.poll_run h.cpu (h.uart mapped) (h.viewEq.pc.trans site) rd
  rw [readEq h.viewEq,eq] at run
  exact run

theorem ModelReplay.uart
    (ready : CpuBoundary w e (raiseSignal (sig k) y))
    (clear : ¬ Resume.Pending (raiseSignal (sig k) y))
    (mapped : Console.Mapped (input e (raiseSignal (sig k) y)))
    (site : let z := raiseSignal (sig k) y
            ((view z).reg 13 = 0xea600003 ∧
              ((∃ a v, Console.Setup z.cpu.RIP a v) ∨ z.cpu.RIP = KernelLinkMap.pinned.uartTxWritePc)) ∨
            (z.cpu.RIP = KernelLinkMap.pinned.uartStatusPollPc ∧ regRdx z.cpu = statusPort)) :
    ModelReplay w e sig k y := by
  rcases site with ⟨base,⟨a,v,setup⟩ | tx⟩ | ⟨poll,port⟩
  · exact recorded ready clear (DeviceIssue.uartSetup mapped setup base)
  · exact recorded ready clear (DeviceIssue.uartTransmit mapped tx base)
  · exact recorded ready clear (DeviceIssue.uartPoll mapped poll port)

end Kernel.Proofs.Direct.BootPair
