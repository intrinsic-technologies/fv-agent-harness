import Kernel.Proofs.ColdGuardSlotRules
import Kernel.Proofs.SlotExit

namespace Kernel.Proofs.Direct.ColdGuard.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotInit hiding restore
open NicExec (GuardCert)
open SlotMap (table cell link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {s : Fin 16} {x y z t : View}

theorem restore (c : Caller s x) (h : Entered s x y) (p : Clear s y 67 z) (l : Huge s z 32 t) :
    GuardCert 4 t (Post s x) := by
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
  apply GuardCert.atPc pc
  guard_step ip20520c with [l.stack]
  · direct_guard [l.stack]
  guard_step ip20520d with [l.stack]
  · direct_guard [l.stack]
  guard_step ip20520f with [l.stack]
  · direct_guard [l.stack]
  refine GuardCert.retTo ip205210 0x2089c7 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [l.stack]
  · direct_readback [l.stack,ret]
  apply GuardCert.done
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

end Kernel.Proofs.Direct.ColdGuard.SlotInit
