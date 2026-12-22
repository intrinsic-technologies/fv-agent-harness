import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsSites
import Kernel.Proofs.PagingEntry

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Saved (orig : View) (m : Ram) : Prop where
  bx : memLoad m 0x123ffa8 64 = orig.regs[3]
  r12 : memLoad m 0x123ffb0 64 = orig.regs[12]
  r13 : memLoad m 0x123ffb8 64 = orig.regs[13]
  r14 : memLoad m 0x123ffc0 64 = orig.regs[14]
  r15 : memLoad m 0x123ffc8 64 = orig.regs[15]
  bp : memLoad m 0x123ffd0 64 = orig.regs[5]
  ret : memLoad m 0x123ffd8 64 = 0x20802d

theorem Saved.frame {x : View} {m n : Ram} (h : Saved x m)
    (f : Frame (Window 0x123ffa8 56) m n) : Saved x n := by
  have area : Inside (Window 0x123ffa8 56) 0x123ffa8 56 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(f.load (n := 64) (area.sub 0 8 (by decide))).trans h.bx,
    (f.load (n := 64) (area.sub 8 8 (by decide))).trans h.r12,
    (f.load (n := 64) (area.sub 16 8 (by decide))).trans h.r13,
    (f.load (n := 64) (area.sub 24 8 (by decide))).trans h.r14,
    (f.load (n := 64) (area.sub 32 8 (by decide))).trans h.r15,
    (f.load (n := 64) (area.sub 40 8 (by decide))).trans h.bp,
    (f.load (n := 64) (area.sub 48 8 (by decide))).trans h.ret⟩

theorem epilogue {x orig : View} (pc : x.pc = 0x203b41) (sp : x.regs[4] = 0x123ff90)
    (saved : Saved orig x.ram)
    (high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → x.regs[j] = orig.regs[j]) :
    GuardCert 8 x (fun y => y.pc = 0x20802d ∧ y.regs[4] = 0x123ffe0 ∧
      y.regs[5] = orig.regs[5] ∧ y.regs[3] = orig.regs[3] ∧
      Paging.upper orig.regs y.regs ∧ y.ram = x.ram) := by
  have ret : memLoad x.ram 0x123ffd8#64 64 = 0x20802d#64 := saved.ret
  apply GuardCert.atPc pc
  journal_rf_exit [sp,Form.add_value,ret]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
  · simpa using saved.bp
  · simpa using saved.bx
  · intro j hj lo
    by_cases hi : 16 ≤ j
    · simpa (disch := omega) using high j hj hi
    · have choices : j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
      rcases choices with rfl | rfl | rfl | rfl
      · simpa using saved.r12
      · simpa using saved.r13
      · simpa using saved.r14
      · simpa using saved.r15

end Kernel.Proofs.Direct.Ramfs
