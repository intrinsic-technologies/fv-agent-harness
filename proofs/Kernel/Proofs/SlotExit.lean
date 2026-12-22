import Kernel.Proofs.SlotEntry
import Kernel.Proofs.SlotLinks

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open SlotMap

def intact (s : Fin 16) (p : Addr) := ¬ pages s p ∧ ¬ Window 0x123ff90 40 p

structure Post (s : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x2089c7
  sp : y.regs[4] = 0x123ffc0
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r14 : y.regs[14] = x.regs[14]
  keep : preserved x.regs y.regs
  flags : y.flags = (cmpSpec 32#64 32#64).store x.flags
  tables : Installed s y.ram
  mem : Frame (intact s) x.ram y.ram

variable {s : Fin 16} {x y z t : View}

theorem Entered.src (h : Entered s x y) (c : Caller s x) (p : Clear s y 67 z) : Source z.ram := by
  apply c.src.frame
  have f := p.frame
  rw [h.mem] at f
  apply Frame.trans ((saved_frame x).mono ?_) (f.mono ?_)
  · intro a ha
    unfold stable at ha
    unfold Window
    omega
  · intro a ha
    refine ⟨stable_off _ _ ha,?_⟩
    unfold stable at ha
    unfold Window
    omega

theorem save_keep (h : Entered s x y) (p : Clear s y 67 z) (l : Huge s z 32 t) :
    Frame (outside s) (saved x) t.ram := by
  rw [← h.mem]
  exact p.frame.trans (l.written.frame.mono fun _ hp => hp.1)

theorem restore (c : Caller s x) (h : Entered s x y) (p : Clear s y 67 z) (l : Huge s z 32 t) :
    Cert 4 t (Post s x) := by
  have fr := save_keep h p l
  have regs : preserved x.regs t.regs := by
    refine preserved.trans (t := y.regs) ?_ (preserved.trans ?_ l.keep)
    · intro j hj lo ne
      exact h.regs _ hj (by simp; omega)
    · intro j hj lo ne
      exact p.keep _ hj (by simp; omega)
  have savedArea : Inside (outside s) 0x123ffa0 32 := by
    have low := (BootPT.slot_bounds s).1
    refine ⟨by decide,by decide,?_⟩
    intro a lo hi
    simp [outside,pages,Window] at *
    omega
  have ret : memLoad t.ram 0x123ffb8#64 64 = 0x2089c7#64 := by
    rw [fr.load (a := 0x123ffb8#64) (n := 64) (savedArea.sub 24 8 (by decide))]
    direct_readback [saved]
    exact c.ret
  have bx : memLoad t.ram 0x123ffa0#64 64 = x.regs[3] := by
    rw [fr.load (a := 0x123ffa0#64) (n := 64) (savedArea.sub 0 8 (by decide))]
    direct_readback [saved]
  have r14 : memLoad t.ram 0x123ffa8#64 64 = x.regs[14] := by
    rw [fr.load (a := 0x123ffa8#64) (n := 64) (savedArea.sub 8 8 (by decide))]
    direct_readback [saved]
  have bp : memLoad t.ram 0x123ffb0#64 64 = x.regs[5] := by
    rw [fr.load (a := 0x123ffb0#64) (n := 64) (savedArea.sub 16 8 (by decide))]
    direct_readback [saved]
  have pc : t.pc = 0x20520c := l.pc
  apply Cert.atPc pc
  slot_exit [l.stack,ret]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,regs.trans ?_,?_,?_,?_⟩
  · simp
  · simp [bx]
  · simp [bp]
  · simp [r14]
  · slot_keeps
  · obtain ⟨_,eq⟩ := p.flags
    rw [l.result rfl,eq,Form.overwrite,h.flags]
  · have words := l.written.words
    rw [finish] at words
    exact words
  · apply Frame.trans ((saved_frame x).mono ?_) (fr.mono ?_)
    · intro a ha
      unfold intact at ha
      unfold Window at ha ⊢
      omega
    · intro a ha
      refine ⟨ha.1,?_⟩
      have := ha.2
      unfold Window at this ⊢
      omega

end Kernel.Proofs.Direct.SlotInit
