import Kernel.Proofs.ConsoleRunCopies
import Kernel.Proofs.ConsoleRunPrologue
import Kernel.Proofs.ConsoleRunQuery

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {m t : Ram} {r : Regs} {i n : Nat}

def Protected (p : Addr) : Prop := ¬ Window 0x123fd30 344 p

theorem Protected.bus (p : Addr) (hp : BusArea p) : Protected p := by
  unfold Protected Window
  rcases hp with table | uart
  · unfold BootPT.area at table
    omega
  · change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at uart
    omega

theorem Protected.kept (fit : i+n ≤ 280) (p : Addr) (hp : Protected p) : Kept i n p := by
  unfold Protected Window at hp
  unfold Kept Window
  omega

theorem Saved.kept (s : Saved r m) (fit : i+n ≤ 280) (fr : Frame (Kept i n) m t) :
    Saved r t := by
  apply s.frame
  refine fr.mono ?_
  intro p hp
  unfold Kept Window
  unfold Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Banner.rom (h : Banner x y) (code : Immutable x.ram) : Immutable y.ram := by
  rw [h.ram]
  apply code.frame
  refine (save_frame x).mono ?_
  intro p hp
  unfold imm inText inRO at hp
  unfold Window
  omega

structure Beginning (x y : View) : Prop where
  pc : y.pc = 0x20a15d
  sp : y.regs[4] = 0x123fd40
  bp : y.regs[5] = 0x123fe80
  bx : y.regs[3] = 0x123fd40
  buf : Tx.Buffer 0 banner y.ram
  saved : Saved x.regs y.ram
  frame : Frame Protected x.ram y.ram

theorem beginReport (pc : x.pc = 0x20a130) (sp : x.regs[4] = 0x123fe88)
    (ret : memLoad x.ram 0x123fe88 64 = 0x208f12) (code : Immutable x.ram) :
    NicExec.GuardCert (12 + (PrepCopy.Bus.cost banner.length+1)) x (Beginning x) := by
  refine (prologue pc sp ret).bind ?_
  intro a h
  apply (Chunk.banner.invoke h.pc h.sp (h.rom code) h.dst h.src h.len).weaken
  intro b out
  refine ⟨out.pc,out.sp,(out.keep 5 (by decide) (by decide)).trans h.bp,
    (out.keep 3 (by decide) (by decide)).trans h.start,out.buf,
    h.stack.kept Chunk.banner.fits out.frame,?_⟩
  refine Frame.trans (m' := a.ram) ?_ (out.frame.mono (Protected.kept Chunk.banner.fits))
  rw [h.ram]
  refine (save_frame x).mono ?_
  intro p hp
  unfold Protected Window at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.Console.Report
