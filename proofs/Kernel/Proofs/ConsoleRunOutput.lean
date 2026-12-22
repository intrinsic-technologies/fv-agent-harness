import Kernel.Proofs.ConsoleRunLength
import Kernel.Proofs.ConsoleRunStream

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Tx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b a c : PlatformState} {i j entry n : Nat} {m : Ram}
  {report : List Uart.Write} {bytes : List UInt8}

structure Built (bytes : List UInt8) (x : View) : Prop where
  pc : x.pc = 0x20a3e9
  sp : x.regs[4] = 0x123fd40
  bp : x.regs[5] = 0x123fe80
  lens : Lengths bytes.length x.regs
  buf : Buffer 0 bytes x.ram
  size : 0 < bytes.length

theorem Lengths.waited (h : Lengths n (view b).regs) (q : Wait.Preserved w e sig b₀ i b j a) :
    Lengths n (view a).regs := by
  refine ⟨(q.keep 3 (by decide) (by decide)).trans h.start,?_,?_⟩
  · rw [q.keep 14 (by decide) (by decide),q.keep 12 (by decide) (by decide),h.stop]
  · rw [q.keep 12 (by decide) (by decide),q.keep 15 (by decide) (by decide),h.diff]

structure Configured (dest : Destination) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) (entry : Nat) (report : List Uart.Write)
    (m : Ram) (bytes : List UInt8) (i : Nat) (b : PlatformState) : Prop where
  pos : Position w e sig b₀ i b
  cursor : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) entry i report (writes bytes)
  frame : Frame (Retained w) m b.cpu.external
  pc : (view b).pc = 0x20a42d
  sp : (view b).regs[4] = 0x123fd40
  bp : (view b).regs[5] = 0x123fe80
  armed : Armed bytes.length (view b).regs
  latch : latchBit b.cpu.external = 0

theorem Configured.start (he : EnvValid c6iMetalLayout e)
    (h : Configured dest w e sig b₀ entry report m bytes i b)
    (lo : 0 < bytes.length) (hi : bytes.length ≤ 280) :
    Resume.PlanCost e sig (ReportStep dest w e sig b₀) 5 i b (fun j c =>
      Sending dest w e sig b₀ entry report m 0 bytes.length bytes j c ∧
        (view c).pc = loopPc 0 bytes.length) := by
  have cert := beginStream h.pc h.armed lo hi
  have plan := h.pos.follow (dest := dest) he cert (by
    rintro y ⟨_,_,_,_,ram⟩
    rw [ram]; exact Frame.refl _)
  apply plan.weaken
  intro j c out
  have fr := out.unchanged (fun _ result => result.2.2.2.2)
  obtain ⟨y,⟨pc,idx,len,regs,_⟩,mt,_⟩ := out.final
  refine ⟨⟨out.pos,h.cursor.through out.le out.silent,
    h.frame.trans (fr.mono fun _ hp => hp.1.1),?_,out.latch.trans h.latch⟩,?_⟩
  · constructor
    · rw [mt.regs,regs 4 (by decide) (by decide),h.sp]
    · rw [mt.regs,regs 5 (by decide) (by decide),h.bp]
    · rw [mt.regs,idx]
    · rw [mt.regs,len]
    · rw [mt.regs,regs 13 (by decide) (by decide),h.armed.port]
  · rw [mt.pc,pc,loopPc,ite_eq_right (Nat.ne_of_lt lo)]

end Kernel.Proofs.Direct.Console.Tx
