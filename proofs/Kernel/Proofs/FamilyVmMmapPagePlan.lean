import Kernel.Proofs.FamilyVmMmapPageMapJournal
import Kernel.Proofs.FamilyVmMmapFreeAlloc

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall MappedPost)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {k : Nat} {b : PlatformState} {m n : Ram}
  {t : Nat} {a d : PlatformState} {o : StepObs}

structure SavedPage (u : View) (m : Ram) : Prop where
  len : memLoad m 0x123fec8#64 64 = u.regs[2]
  addr : memLoad m 0x123fed0#64 64 = u.regs[6]
  fixed : memLoad m 0x123fedc#64 32 = fixedOf u.regs[8]

theorem SavedPage.frame {P : Addr → Prop} (h : SavedPage u m) (f : Frame P m n)
    (sub : ∀ q, Window 0x123fec8 24 q → P q) : SavedPage u n := by
  have ld (a : Addr) (k : Nat) (lo : 0x123fec8 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 0x123fee0) :
      memLoad n a k = memLoad m a k :=
    f.load ⟨by omega,by omega,fun q l2 h2 => sub q (by unfold Window; omega)⟩
  exact ⟨(ld _ 64 (by decide) (by decide)).trans h.len,(ld _ 64 (by decide) (by decide)).trans h.addr,
    (ld _ 32 (by decide) (by decide)).trans h.fixed⟩

theorem SavedPage.transfer (h : SavedPage u m) (f : Frame Inputs m n) : SavedPage u n :=
  h.frame f fun _ q => by unfold Window at q; exact stackInput (by omega) (by omega)

structure PageInv (s : Fin 16) (u : View) (m : Ram) : Prop where
  fix : FixInv s u m
  saved : SavedPage u m

theorem PageInv.transfer (g : PageInv s u m) (f : Frame Inputs m n) : PageInv s u n :=
  ⟨g.fix.transfer f,g.saved.transfer f⟩

theorem PageInv.below (g : PageInv s u m) (f : Frame (fun p => ¬ Window 0x123fe18 176 p) m n) :
    PageInv s u n :=
  ⟨g.fix.low (f.mono fun _ h hw => h (by unfold Window at hw ⊢; omega)),
    g.saved.frame f fun _ h hw => by unfold Window at h hw; omega⟩

theorem PageHead.matches {q c : Nat} {z : View} {d : PlatformState}
    (h : PageHead u q c z) (mt : Matches z (view d)) : PageHead u q c (view d) :=
  ⟨by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.bp,
    by rw [mt.regs]; exact h.bx,by rw [mt.regs]; exact h.run,by rw [mt.regs]; exact h.size,
    by rw [mt.regs]; exact h.lim⟩

theorem PageFound.matches {q : Nat} {z : View} {d : PlatformState}
    (h : PageFound u q z) (mt : Matches z (view d)) : PageFound u q (view d) :=
  ⟨by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.bp,
    by rw [mt.regs]; exact h.bx,by rw [mt.regs]; exact h.size,by rw [mt.regs]; exact h.low⟩

def PageOut (u : View) (z : View) : Prop :=
  (∃ q c, 0 < c ∧ c + 8191 ≤ q ∧ q < 16383 ∧
      bump (c * 4096) = Direct.UserAlloc.pageUp u.regs[2] ∧ PageFound u q z) ∨
    (z.pc = 0x20b8f0 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[5] = 0x123ff10 ∧ z.regs[13] = u.regs[2] ∧
      z.regs[14] = u.regs[6] ∧ z.regs[12].setWidth 32 = fixedOf u.regs[8])

theorem lastPage {q : Nat} (hq : q ≤ 16384) :
    (cursor4K q).toNat ≤ 0x103eeefff ↔ q ≤ 16110 := by
  rw [cursor4K_nat hq]
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
