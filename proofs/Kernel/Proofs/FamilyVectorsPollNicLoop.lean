import Kernel.Proofs.FamilyVectorsPollLoop
import Kernel.Proofs.ScheduleRunRetryStack
import Kernel.Proofs.SysTransitionStoreTick

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition (procWord ParkKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {t ret : Addr} {i : Fin 16} {x y z : View} {l : Nat} {m n : Ram}

def NicFrame (t p : Addr) : Prop := ¬ RevField t p ∧ ¬ Window (t.toNat - 360) 16 p

theorem Stack.off_helper (st : Stack t) {p : Addr} (hp : offStack t p) : NicFrame t p :=
  ⟨st.off_rev hp,by unfold offStack Window at hp; unfold Window; have := st.lo; omega⟩

theorem Saved.after_scanN (h : Saved i t ret x m) (st : Stack t) (fr : Frame (NicFrame t) m n) :
    Saved i t ret x n := by
  have := st.lo
  refine ⟨UserCopy.Words.frame h.words st.saves (fr.mono ?_),h.args.frame st (fr.mono ?_),?_,
    h.frame.trans (fr.mono fun p hp => st.off_helper hp.1)⟩
  · intro p hp
    rw [st.shift48] at hp
    unfold Window at hp
    refine ⟨?_,?_⟩
    · rintro ⟨j,hj,e|e⟩ <;> omega
    · unfold Window; omega
  · intro p hp
    unfold Window at hp
    refine ⟨?_,?_⟩
    · rintro ⟨j,hj,e|e⟩ <;> omega
    · unfold Window; omega
  · have dl : deadline i n = deadline i m :=
      (fr.mono fun p hp => st.off_helper hp).load (n := 64) (st.field i (off := 768) (by decide))
    rw [dl]
    exact h.clock

structure LoopN (t : Addr) (cnt : Nat) (y0 : View) (j : Nat) (z : View) : Prop where
  pc : z.pc = if j = cnt then 0x20886a else 0x20877c
  bp : z.regs[5] = t - 8
  idx : j < cnt → z.regs[12] = bump j
  size : z.regs[13] = bump cnt
  sp : z.regs[4] = t - 344
  proc : z.regs[14] = Schedule.procAddr 0
  frame : Frame (NicFrame t) y0.ram z.ram

theorem LoopN.start (h : AtScan 0 t ret x y) (ne : count x ≠ 0) :
    LoopN t (count x).toNat y 0 y := by
  have nz : 0 ≠ (count x).toNat := fun e => ne (BitVec.eq_of_toNat_eq (by rw [← e]; rfl))
  refine ⟨?_,h.bp,fun _ => ?_,?_,h.sp,h.proc,.refl _⟩
  · rw [h.pc,ite_eq_right ne,ite_eq_right nz]
  · rw [h.index ne]; rfl
  · rw [h.size]; unfold bump; simp

theorem LoopN.finish (h : AtScan 0 t ret x y) (st : Stack t)
    (lp : LoopN t (count x).toNat y (count x).toNat z) :
    z.pc = 0x20886a ∧ Scanned 0 t ret z.regs[15] x z :=
  ⟨by rw [lp.pc,ite_eq_left rfl],⟨h.toSaved.after_scanN st lp.frame,lp.sp,lp.bp,lp.proc,rfl⟩⟩

theorem mask_ram_eq {y' : View} (h : y'.ram = y.ram) :
    (Direct.HighCert.mask w y').ram = (Direct.HighCert.mask w y).ram := by
  have m1 := Direct.HighCert.Shadow.masked w y'
  have m2 := Direct.HighCert.Shadow.masked w y
  apply Std.ExtHashMap.ext_getElem?
  intro p
  change peek _ p = peek _ p
  by_cases key : w.inPayload 3 p
  · exact (m1.absent p key).trans (m2.absent p key).symm
  · rw [← m1.mem p key,← m2.mem p key,h]

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
