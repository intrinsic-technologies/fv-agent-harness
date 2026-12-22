import Kernel.Proofs.FamilyVectorsPollFreshEntry
import Kernel.Proofs.FamilyVectorsPollSteps

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep WideKeep widen_kfree widen_klow)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (PollAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {h : PlatformState}
  {i : Fin 16} {l : Nat}

theorem PollAt.masked (hw : valid w) (pa : PollAt i (view h)) :
    PollAt i (Direct.HighCert.mask w (view h)) := by
  have m := Direct.HighCert.Shadow.masked w (view h)
  have mf := Direct.HighCert.mask_frame w (view h)
  have regs : (Direct.HighCert.mask w (view h)).regs = (view h).regs := m.regs.symm
  have r7 : (Direct.HighCert.mask w (view h)).regs[7] = Schedule.procAddr i := by rw [regs]; exact pa.proc
  have fld : ∀ off, off + 8 ≤ 912 →
      SysTransition.saved (Direct.HighCert.mask w (view h)) off = SysTransition.saved (view h) off := by
    intro off fit
    refine RunGuardCold.Fresh.saved_field pa.proc r7 fit (mf.mono fun q hq => low_unmasked hw ?_)
    have := i.isLt
    omega
  refine ⟨m.pc.symm.trans pa.pc,by rw [regs]; exact pa.top,r7,?_,?_,?_,?_⟩
  · rw [regs,pa.buf]; exact (fld 0x248 (by decide)).symm
  · rw [regs,pa.cnt]; exact (fld 0x250 (by decide)).symm
  · rw [regs,pa.tim]; exact (fld 0x258 (by decide)).symm
  · rw [← pa.word]
    exact mf.load (n := 64) ⟨by decide,by decide,fun q _ hq => low_unmasked hw (by
      simp only [BitVec.reduceToNat] at hq; omega)⟩

theorem invalidAt {t ret : Addr} {a : View} (st : Stack t) (pc : a.pc = 0x208680)
    (top : a.regs[4] = t) (cntEq : a.regs[2] = count a) (word : memLoad a.ram t 64 = ret)
    (low : ret.toNat < 2^30) (big : 32 < (count a).toNat) :
    Cert 4 a (fun z => z.pc = ret ∧ z.regs[4] = t + 8 ∧ z.regs[0] = invalid ∧
      KeepsRegs [0,4] a.regs z.regs ∧ z.ram = a.ram) := by
  apply (SysTransition.poll_size (x := a) pc).bind (m := 1)
  intro z p
  have atRet : z.pc = 0x2088c5 := by rw [p.pc,cntEq,ite_eq_left big]
  have top' : z.sp = t := (p.keep 4 (by decide) (by decide)).trans top
  have inside : Inside Inputs t 8 := by
    have := st.lo
    have := st.hi
    exact ⟨by omega,by omega,fun p lo hi => Workspace.input (.inr (.inl ⟨by omega,by omega⟩))⟩
  refine Cert.retTo ip2088c5 ret low atRet (top'.symm ▸ inside)
    (by rw [p.ram,top',word]) (.done ⟨rfl,?_,?_,?_,p.ram⟩)
  · change (Vector.set z.regs 4 (z.sp+8))[4] = _
    rw [Vector.getElem_set_self,top']
  · change (Vector.set z.regs 4 (z.sp+8))[0] = _
    rw [Vector.getElem_set_ne _ _ (by decide),p.ax]
  · intro j hj clean
    have ne : 4 ≠ j := by simp at clean; omega
    change (Vector.set z.regs 4 (z.sp+8))[j] = _
    rw [Vector.getElem_set_ne _ _ ne,p.keep j hj (by simp at clean ⊢; omega)]

theorem invalidExitAt {t ret : Addr} {xm z : View}
    (hp : z.pc = ret ∧ z.regs[4] = t + 8 ∧ z.regs[0] = invalid ∧
      KeepsRegs [0,4] xm.regs z.regs ∧ z.ram = xm.ram) : PollExit i t ret xm z := by
  obtain ⟨pc,sp,ax,keep,ram⟩ := hp
  unfold PollExit
  exact ⟨invalid,⟨pc,sp,ax,keep 3 (by decide) (by decide),keep 5 (by decide) (by decide),
    keep 12 (by decide) (by decide),keep 13 (by decide) (by decide),
    keep 14 (by decide) (by decide),keep 15 (by decide) (by decide)⟩,by rw [ram]; exact Frame.refl _⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.invalidAt
end Kernel.Proofs.Direct.SlotModel.StackCopy
