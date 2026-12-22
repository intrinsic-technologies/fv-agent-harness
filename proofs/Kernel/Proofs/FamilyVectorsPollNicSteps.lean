import Kernel.Proofs.FamilyVectorsPollNicLoop
import Kernel.Proofs.FamilyVectorsPollSteps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {t : Addr} {xm y z : View} {j l : Nat} {m n : Ram}

def LoopAt (t ret : Addr) (xm : View) (j : Nat) (z : View) : Prop :=
  ∃ y0, AtScan 0 t ret xm y0 ∧ count xm ≠ 0 ∧ LoopN t (count xm).toNat y0 j z

theorem Stage.cases {base : PlatformState} {J : Addr → UInt8 → Prop} {R S T1 T2 : View → Prop}
    (st : Stage w e a R l c) (h : ∀ z, R z → T1 z ∨ T2 z)
    (k1 : Stage w e a T1 l c →
      ∃ n, Resume.PlanCost e sig (SysTransition.PollTick w e sig base J) n l c (Stage w e a S))
    (k2 : Stage w e a T2 l c →
      ∃ n, Resume.PlanCost e sig (SysTransition.PollTick w e sig base J) n l c (Stage w e a S)) :
    ∃ n, Resume.PlanCost e sig (SysTransition.PollTick w e sig base J) n l c (Stage w e a S) := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  obtain ⟨r1,r2,r3,r4,r5,r6,y,⟨z,hz,sh⟩,same,fr⟩ := res
  rcases h z hz with s | t'
  · exact k1 ⟨d,thr,mx1,⟨r1,r2,r3,r4,r5,r6,y,⟨z,s,sh⟩,same,fr⟩,hm,kc,mx2⟩
  · exact k2 ⟨d,thr,mx1,⟨r1,r2,r3,r4,r5,r6,y,⟨z,t',sh⟩,same,fr⟩,hm,kc,mx2⟩

theorem Stage.mono {R S : View → Prop} (st : Stage w e a R l c) (h : ∀ z, R z → S z) :
    Stage w e a S l c := by
  obtain ⟨d,thr,mx1,res,hm,kc,mx2⟩ := st
  obtain ⟨r1,r2,r3,r4,r5,r6,y,⟨z,hz,sh⟩,same,fr⟩ := res
  exact ⟨d,thr,mx1,⟨r1,r2,r3,r4,r5,r6,y,⟨z,h z hz,sh⟩,same,fr⟩,hm,kc,mx2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem frame_call (st : Stack t) (v : Addr) : Frame (NicFrame t) m (memStore m (t-352) v) := by
  have n352 := st.shift352
  have := st.lo
  have := st.hi
  refine Frame.afterWrite _ _ v (.refl _) (by omega) ?_
  intro p hp lo hi
  apply hp.2
  unfold Window
  rw [n352] at lo hi
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem frame_ret {s ret : Addr} (st : Stack t) (hs : s = t - 352) {x' y' : View}
    (r : NetRun.Ready.Returned s ret x' y') : Frame (NicFrame t) x'.ram y'.ram := by
  have n352 := st.shift352
  have := st.lo
  apply r.frame.mono
  intro p hp hw
  apply hp.2
  rw [hs,n352] at hw
  unfold Window at hw ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem frame_rev (st : Stack t) (hk : j < 32) (v : BitVec 16) :
    Frame (NicFrame t) m (memStore m (t - 344#64 + bump (8*j + 6)) v) := by
  have a0 := st.arr_nat (8*j+6) (by omega)
  refine Frame.afterWrite _ _ v (.refl _) (by have := st.hi; omega) ?_
  intro p hp lo hi
  apply hp.1
  refine ⟨j,hk,?_⟩
  rw [a0] at lo hi
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ret_sp {s ret : Addr} {x' y' : View} (hs : s = t - 352)
    (r : NetRun.Ready.Returned s ret x' y') : y'.regs[4] = t - 344 := by
  rw [r.sp,hs]
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
