import Kernel.Proofs.ConsoleRunWait
import Kernel.Proofs.ConsoleRunBranch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {i j k : Nat} {pc atCall ret next : Addr} {mask : UInt8}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b a c : PlatformState}

structure Preserved (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  pos : Position w e sig b₀ j c
  le : i ≤ j
  silent : Silent (obsWith e sig b₀) i j
  frame : Frame (Outside w) b.cpu.external c.cpu.external
  sp : (view c).regs[4] = 0x123fd40
  base : (view c).regs[5] = (view b).regs[5]
  keep : KeepsRegs [0,1,2,4,5,6,7,8,9,10] (view b).regs (view c).regs

theorem Preserved.latch (h : Preserved w e sig b₀ i b j c) :
    latchBit c.cpu.external = latchBit b.cpu.external :=
  latch_frame (h.frame.mono fun p hp => ⟨uart_stable h.pos.ready.cpu.world p hp,
    bus_outside p (.inr hp)⟩)

theorem Preserved.cursor (h : Preserved w e sig b₀ i b j c) {report rest : List Uart.Write}
    (cur : Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) k i report rest) :
    Cursor dest w e (traceWith e sig b₀) (obsWith e sig b₀) k j report rest :=
  cur.through h.le h.silent

theorem invoke (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (req : Request pc atCall ret mask) (ip : (view b).pc = pc) (sp : (view b).regs[4] = 0x123fd40) :
    Resume.PrefixPlan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Preserved w e sig b₀ i b j c ∧ (view c).pc = ret ∧
      ((view c).regs[0] = 0 ∨ ((view c).regs[0] = 1 ∧
        uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) j mask))) := by
  have first := pos.follow (dest := dest) he (request req ip) (by
    rintro y ⟨_,_,_,ram⟩
    rw [ram]
    exact Frame.refl _)
  apply first.toPrefix.bind
  intro k a mid
  have mem := mid.unchanged (fun _ h => h.2.2.2)
  obtain ⟨y,⟨pc',arg,saved,_⟩,mt,_⟩ := mid.final
  have rsp : (view a).regs[4] = 0x123fd40 := by
    rw [mt.regs,saved 4 (by decide) (by decide),sp]
  have maskAt : (view a).regs[7].setWidth 8 = mask.toBitVec := by rw [mt.regs,arg]
  apply (run (dest := dest) he mid.pos req.call (mt.pc.trans pc') rsp maskAt).weaken
  intro j c out
  refine ⟨⟨out.pos,Nat.le_trans mid.le out.le,mid.silent.trans out.silent,
    (mem.mono fun _ hp => hp.1).trans out.frame,out.sp,?_,?_⟩,out.pc,out.value⟩
  · rw [out.base,mt.regs,saved 5 (by decide) (by decide)]
  · have regs := out.keep
    rw [mt.regs] at regs
    exact (saved.mono (by simp)).trans (regs.mono (by simp))

end Kernel.Proofs.Direct.Console.Wait
