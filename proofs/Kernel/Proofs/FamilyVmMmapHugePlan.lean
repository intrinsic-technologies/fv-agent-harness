import Kernel.Proofs.FamilyVmMmapHugeLoopJournal
import Kernel.Proofs.FamilyVmMmapSmallPlan
import Kernel.Proofs.FamilyVmMapLoggedHugeVm
import Kernel.Proofs.FamilyVmMmapSmallInv

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor2M kept brkArea)
open Kernel.Proofs.Direct.UserMap (LayoutWords count_nat)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.SlotModel.UserImage (offHuge hugeEntry hugeSlice MappedCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {i j stop k : Nat} {b : PlatformState} {m n : Ram}
  {t : Nat} {a d : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem FixInv.mappedHuge (g : FixInv s u m) (hw : valid w) (hi : i < hugePages s)
    (fr : Frame (fun p => Resume.StableByte w p ∧ offHuge s i p) m n)
    (lay : LayoutWords n) : FixInv s u n := by
  have sl := s.isLt
  have cn := count_nat s
  have loc := hugeEntry s (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  have high := (hugeSlice hi).high.lo
  refine ⟨lay,g.frame.trans (fr.mono fun _ h =>
      ⟨Direct.Inputs.stable hw h.2,SlotModel.UserImage.offHuge.kept hi h.1⟩),
    g.brk.trans (fr.mono fun _ h => ⟨Direct.Inputs.stable hw (brkAreaInput h),?_⟩),
    g.words.frame fr fun _ h => ⟨Direct.Inputs.stable hw (wordsInput h),
      SlotModel.UserImage.offHuge.above hi (by unfold Window at h ⊢; omega)⟩⟩
  unfold brkArea Window at h
  unfold offHuge
  rw [count_nat]
  unfold Window
  omega

structure HugeTop (u : View) (i j stop : Nat) (y : View) : Prop extends HugeHead u i j stop y where
  sp : y.regs[4] = 0x123fec0
  bp : y.regs[5] = 0x123ff10

omit [Kernel.Proofs.NetworkConfig] in
theorem HugeTop.matches {z : View} {d : PlatformState} (h : HugeTop u i j stop z)
    (mt : Matches z (view d)) : HugeTop u i j stop (view d) :=
  ⟨⟨by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.r12,by rw [mt.regs]; exact h.r13,
    by rw [mt.regs]; exact h.r14⟩,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.bp⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
