import Kernel.Proofs.TrapLandingVector
import Kernel.Proofs.TrapLandingFrame

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform UserFault
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {v : Int}

theorem selector_past (v : Int) (x : View) :
    memLoad (normalizedFrame v x).ram 0x123ffe0 8 = memLoad x.ram 0x123ffe0 8 := by
  unfold normalizedFrame
  cases withError v <;> direct_readback [header,padded]

theorem entry_dispatch (h : Hardware v) (pc : x.pc = stubPc v h) (sp : x.regs[4] = stubSp v)
    (user : memLoad x.ram 0x123ffe0 8 = 0x2b) :
    Cert (stubSteps v + 20) x (Handoff (normalizedFrame v x)) := by
  apply (stub h pc sp).bind (m := 20)
  rintro _ rfl
  exact common rfl (by simp [normalizedFrame,header,View.put]) ((selector_past v x).trans user)

def errorSlot (v : Int) (m : Ram) : Addr :=
  if withError v then memLoad m 0x123ffd0 64 else 0

structure Handler (v : Int) (x y : View) : Prop where
  pc : y.pc = 0x200d00
  sp : y.regs[4] = 0x123ff48
  arg : y.regs[7] = 0x123ff50
  keep : KeepsRegs [4,7] x.regs y.regs
  frame : Frame (fun p => ¬Window 0x123ff48 144 p) x.ram y.ram
  ret : memLoad y.ram 0x123ff48 64 = 0x20749b
  number : memLoad y.ram 0x123ffc8 64 = vector v
  error : memLoad y.ram 0x123ffd0 64 = errorSlot v x.ram

theorem Handoff.handler (h : Handoff (normalizedFrame v x) y) : Handler v x y := by
  refine ⟨h.pc,h.sp,h.arg,?_,?_,h.ret,h.vector.trans ?_,?_⟩
  · apply KeepsRegs.trans _ h.keep
    intro j hj keep
    simp at keep
    unfold normalizedFrame
    cases withError v <;> simp [header,padded,View.put,Ne.symm keep.1]
  · refine Frame.trans ?_ (h.frame.mono ?_)
    · unfold normalizedFrame
      cases withError v <;> direct_frame [header,padded]
    · unfold Window
      intros
      omega
  · exact read_back _ _ _ (by decide) (by decide)
  · have past : Inside (fun p => ¬Window 0x123ff48 128 p) 0x123ffd0 8 := by
      refine ⟨by decide,by decide,?_⟩
      intro p lo _
      change 0x123ffd0 ≤ p.toNat at lo
      unfold Window
      omega
    rw [h.frame.load (n := 64) past]
    unfold normalizedFrame errorSlot
    cases withError v <;> direct_readback [header,padded]

theorem dispatch (h : Hardware v) (pc : x.pc = stubPc v h) (sp : x.regs[4] = stubSp v)
    (user : memLoad x.ram 0x123ffe0 8 = 0x2b) :
    Cert (stubSteps v + 20) x (Handler v x) :=
  (entry_dispatch h pc sp user).weaken fun _ hh => hh.handler

end Kernel.Proofs.Direct.SlotModel.TrapLanding
