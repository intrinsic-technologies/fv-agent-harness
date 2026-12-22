import Kernel.Proofs.ConsoleRunTx
import Kernel.Proofs.ConsoleRunRequest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Tx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def writes (bytes : List UInt8) : List Uart.Write :=
  bytes.map fun ch => ⟨0,ch,true⟩

structure Registers (offset size : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fd40
  base : x.regs[5] = 0x123fe80
  index : x.regs[3] = bump offset
  len : x.regs[12] = bump size
  port : x.regs[13] = 0xea600003

structure Sending (dest : Destination) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (entry : Nat) (report : List Uart.Write) (m : Ram)
    (offset size : Nat) (bytes : List UInt8) (i : Nat) (b : PlatformState) : Prop where
  pos : Position w e sig b₀ i b
  cursor : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) entry i report (writes bytes)
  frame : Frame (Retained w) m b.cpu.external
  regs : Registers offset size (view b)
  latch : latchBit b.cpu.external = 0

structure End (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (m : Ram) (i : Nat) (b : PlatformState) : Prop where
  pos : Position w e sig b₀ i b
  frame : Frame (Retained w) m b.cpu.external
  pc : (view b).pc = 0x20a46c
  sp : (view b).regs[4] = 0x123fd40
  base : (view b).regs[5] = 0x123fe80

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b a c : PlatformState} {i j entry offset size : Nat} {m : Ram}
  {report : List Uart.Write} {bytes : List UInt8} {ch : UInt8}

theorem Sending.waited (h : Sending dest w e sig b₀ entry report m offset size bytes i b)
    (pre : Wait.Preserved w e sig b₀ i b j c) :
    Sending dest w e sig b₀ entry report m offset size bytes j c := by
  refine ⟨pre.pos,pre.cursor h.cursor,h.frame.trans (pre.frame.mono (fun _ hp => hp.1)),
    ⟨pre.sp,pre.base.trans h.regs.base,?_,?_,?_⟩,pre.latch.trans h.latch⟩
  · exact (pre.keep 3 (by decide) (by decide)).trans h.regs.index
  · exact (pre.keep 12 (by decide) (by decide)).trans h.regs.len
  · exact (pre.keep 13 (by decide) (by decide)).trans h.regs.port

theorem Sending.finish (h : Sending dest w e sig b₀ entry report m offset size bytes i b)
    (pc : (view b).pc = 0x20a46c) : End w e sig b₀ m i b :=
  ⟨h.pos,h.frame,pc,h.regs.sp,h.regs.base⟩

theorem Sending.put (he : EnvValid c6iMetalLayout e)
    (h : Sending dest w e sig b₀ entry report m offset size (ch::bytes) i b)
    (pc : (view b).pc = 0x20a44e) (buf : Buffer offset (ch::bytes) m)
    (ready : uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) i 0x20) :
    Resume.PlanCost e sig (ReportStep dest w e sig b₀) 2 i b (fun j c =>
      Sending dest w e sig b₀ entry report m offset size bytes j c ∧ (view c).pc = 0x20a45a) := by
  have cert := load pc h.regs.base h.regs.index (buf.frame h.pos.ready.cpu.world h.frame)
  have rd := h.pos.follow (dest := dest) he cert (by
    rintro y ⟨_,_,_,ram⟩
    rw [ram]; exact Frame.refl _)
  apply rd.bind (m := 1)
  intro k a post
  have fr := post.unchanged (fun _ result => result.2.2.2)
  obtain ⟨y,⟨ip,byte,keep,_⟩,mt,_⟩ := post.final
  have same : KeepsRegs [0] (view b).regs (view a).regs := by rw [mt.regs]; exact keep
  have addr := (same 13 (by decide) (by decide)).trans h.regs.port
  have data : (view a).regs[0].setWidth 8 = ch.toBitVec := by rw [mt.regs,byte]
  have cur : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) entry k report
      (⟨0,ch,true⟩ :: writes bytes) := h.cursor.through post.le post.silent
  have atTx : a.cpu.RIP = 0x20a456 := mt.pc.trans ip
  have clear := post.latch.trans h.latch
  have tx := transmit he post.pos atTx addr data clear (post.ready ready) cur
  apply (tx.map (Q := ReportStep dest w e sig b₀) (fun _ _ _ _ _ step => Or.inr step)).weaken
  intro j c out
  have final : (view c).regs = (view a).regs := out.stored.regs
  refine ⟨⟨out.position,out.cursor,h.frame.trans ?_,?_,out.stored.latch.trans clear⟩,?_⟩
  · exact (fr.mono (fun _ hp => hp.1.1)).trans
      (out.stored.frame.mono fun _ hp => ⟨hp.1.1,hp.2⟩)
  · constructor
    · rw [final,same 4 (by decide) (by decide),h.regs.sp]
    · rw [final,same 5 (by decide) (by decide),h.regs.base]
    · rw [final,same 3 (by decide) (by decide),h.regs.index]
    · rw [final,same 12 (by decide) (by decide),h.regs.len]
    · rw [final,same 13 (by decide) (by decide),h.regs.port]
  · change c.cpu.RIP = _
    rw [out.stored.pc,atTx]
    rfl

end Kernel.Proofs.Direct.Console.Tx
