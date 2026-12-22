import Kernel.Proofs.ConsoleRunWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i j k : Nat} {b₀ orig b c : PlatformState} {report rest : List Uart.Write}
  {pc p : Addr} {v : BitVec 8} {dlab ch : UInt8}

def setupLog : List Uart.Write :=
  [⟨3,3,false⟩,⟨1,0,false⟩,⟨3,0x80,false⟩,⟨0,1,false⟩,
   ⟨1,0,false⟩,⟨3,3,false⟩,⟨2,0xc7,false⟩,⟨4,3,false⟩]

structure Control (dest : Destination) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b₀ orig : PlatformState) (j : Nat)
    (report rest : List Uart.Write) (pc : Addr) (dlab : UInt8)
    (i : Nat) (b : PlatformState) : Prop where
  pos : Position w e sig b₀ i b
  cursor : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) j i report rest
  ip : b.cpu.RIP = pc
  base : (view b).reg 13 = 0xea600003
  latch : latchBit b.cpu.external = dlab
  first : Writes (obsWith e sig b₀) i = [] →
    uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) i 0x40
  regs : b.cpu.GPR = orig.cpu.GPR
  flags : b.cpu.RFLAGS = orig.cpu.RFLAGS
  frame : Frame (Unchanged w) orig.cpu.external b.cpu.external

theorem Control.advance (he : EnvValid c6iMetalLayout e) (site : Setup pc p v)
    (ctrl : (p == Uart.page.base && dlab == 0) = false)
    (h : Control dest w e sig b₀ orig j report
      (⟨p.toNat - Uart.page.base.toNat,UInt8.ofBitVec v,false⟩ :: rest) pc dlab i b) :
    Resume.PlanCost e sig (Access dest w e sig b₀) 1 i b
      (Control dest w e sig b₀ orig j report rest (pc + 5) ((Op.setup p v).postLatch dlab)) := by
  have atSite : (Op.setup p v).At (input e b) :=
    ⟨show Setup b.cpu.RIP p v from h.ip.symm ▸ site,h.base⟩
  have ev : (Op.setup p v).output (input e b) =
      [⟨p.toNat - Uart.page.base.toNat,UInt8.ofBitVec v,false⟩] := by
    change [uartEvent b.cpu.external p v] = _
    unfold uartEvent
    rw [h.latch,ctrl]
  apply (emit he h.pos atSite h.cursor ev (.inl ⟨rfl,h.first⟩)).weaken
  intro k c out
  have st := out.stored
  refine ⟨out.position,out.cursor,?_,?_,?_,fun bad => (out.nonempty bad).elim,
    st.regs.trans h.regs,st.flags.trans h.flags,h.frame.trans st.frame⟩
  · rw [st.pc,h.ip]; rfl
  · exact (congrArg (fun g => g[gprIndex 13]) st.regs).trans h.base
  · rw [st.latch,h.latch]

theorem configure (he : EnvValid c6iMetalLayout e) (start : Position w e sig b₀ i b)
    (ip : b.cpu.RIP = 0x20a405) (base : (view b).reg 13 = 0xea600003)
    (ready : uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) i 0x40)
    (cur : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) j i report
      (setupLog ++ rest)) :
    Resume.PlanCost e sig (Access dest w e sig b₀) 8 i b
      (Control dest w e sig b₀ b j report rest 0x20a42d 0) := by
  have init : Control dest w e sig b₀ b j report (setupLog ++ rest) 0x20a405
      (latchBit b.cpu.external) i b :=
    ⟨start,cur,ip,base,rfl,fun _ => ready,rfl,rfl,.refl _⟩
  apply (Control.advance he .line (dlab := latchBit b.cpu.external) rfl init).bind (m := 7)
  intro _ _ line
  apply (Control.advance he .interrupts (dlab := 0) rfl line).bind (m := 6)
  intro _ _ irq
  apply (Control.advance he .latch (dlab := 0) rfl irq).bind (m := 5)
  intro _ _ latch
  apply (Control.advance he .divisorLow (dlab := 0x80) rfl latch).bind (m := 4)
  intro _ _ low
  apply (Control.advance he .divisorHigh (dlab := 0x80) rfl low).bind (m := 3)
  intro _ _ high
  apply (Control.advance he .restore (dlab := 0x80) rfl high).bind (m := 2)
  intro _ _ restore
  apply (Control.advance he .fifo (dlab := 0) rfl restore).bind (m := 1)
  intro _ _ fifo
  exact Control.advance he .modem (dlab := 0) rfl fifo

theorem transmit (he : EnvValid c6iMetalLayout e) (start : Position w e sig b₀ i b)
    (ip : b.cpu.RIP = 0x20a456) (base : (view b).reg 13 = 0xea600003)
    (byte : ((view b).reg 0).setWidth 8 = ch.toBitVec)
    (lcr : latchBit b.cpu.external = 0)
    (ready : uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) i 0x20)
    (cur : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) j i report
      (⟨0,ch,true⟩ :: rest)) :
    Resume.PlanCost e sig (Access dest w e sig b₀) 1 i b
      (Emitted dest w e sig b₀ j report rest .send b) := by
  refine emit he start ⟨ip,base⟩ cur ?_ (.inr ⟨rfl,ip,ready⟩)
  change [uartEvent b.cpu.external Uart.page.base (((view b).reg 0).setWidth 8)] = _
  unfold uartEvent
  rw [byte,lcr]
  rfl

end Kernel.Proofs.Direct.Console
