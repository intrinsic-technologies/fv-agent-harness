import Kernel.Proofs.Loop
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def submitOutside (p : Addr) :=
  ¬ Window 0x123fe70 24 p ∧ ¬ Window 0x123fde8 8 p

def submitPush (x : View) : Ram :=
  memStore (memStore (memStore x.ram 0x123fe80 x.regs[5]) 0x123fe78 x.regs[14])
    0x123fe70 x.regs[3]

def submitStack (x : View) : Ram :=
  memStore (submitPush x) 0x123fde8 0x209f53#64

structure SubmitSaved (r : Regs) (ret : Addr) (m : Ram) : Prop where
  bx : memLoad m 0x123fe70 64 = r[3]
  r14 : memLoad m 0x123fe78 64 = r[14]
  bp : memLoad m 0x123fe80 64 = r[5]
  returnPc : memLoad m 0x123fe88 64 = ret

variable {x : View} {r : Regs} {m t : Ram} {ret : Addr}

theorem SubmitSaved.frame (h : SubmitSaved r ret m) (f : Frame (Window 0x123fe70 32) m t) :
    SubmitSaved r ret t := by
  have area : Inside (Window 0x123fe70 32) 0x123fe70 32 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(f.load (a := 0x123fe70) (n := 64) (area.sub 0 8 (by decide))).trans h.bx,
    (f.load (a := 0x123fe78) (n := 64) (area.sub 8 8 (by decide))).trans h.r14,
    (f.load (a := 0x123fe80) (n := 64) (area.sub 16 8 (by decide))).trans h.bp,
    (f.load (a := 0x123fe88) (n := 64) (area.sub 24 8 (by decide))).trans h.returnPc⟩

theorem submitSaved (outer : WordAt x.ram 0x123fe88 ret) :
    SubmitSaved x.regs ret (submitStack x) := by
  constructor <;> direct_readback [submitStack,submitPush]
  exact outer.read

theorem submitFrame (x : View) : Frame submitOutside x.ram (submitStack x) := by
  unfold submitStack submitPush
  refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  all_goals
    intro p hp lo hi
    unfold submitOutside Window at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega

theorem submitReturn (x : View) : WordAt (submitStack x) 0x123fde8 0x209f53 :=
  WordAt.write _ _ _

end Kernel.Proofs.Direct.FlowCert
