import Kernel.Proofs.NicAdminGetcwdLoopFrame
import Kernel.Proofs.NicAdminGetcwdRootBody
import Kernel.Proofs.NicAdminGetcwdNoEntAnswer

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

open SlotModel.ProcessRun (setupRam LoopKeep GetcwdSaves)

theorem setupKeep (rs : Direct.ProcessRun.Regs) (m : Ram) : Frame KeepRec m (setupRam rs m) := by
  unfold setupRam SlotModel.ProcessRun.getcwdFrameRam
  repeat' first
    | exact Frame.refl _
    | refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  all_goals
    intro p hp lo hi
    have := KeepRec.bounds hp
    simp only [BitVec.reduceToNat] at lo hi
    omega

theorem setupSaves (rs : Direct.ProcessRun.Regs) (m : Ram)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) : GetcwdSaves rs (setupRam rs m) := by
  constructor <;>
    simp (disch := (unfold Separate; simp only [BitVec.reduceToNat]; omega)) only
      [setupRam,SlotModel.ProcessRun.getcwdFrameRam,read_past,word64_at,ret]

theorem setupLocals (rs : Direct.ProcessRun.Regs) (m : Ram) :
    memLoad (setupRam rs m) 0x123fed0 64 = rs[2] ∧ memLoad (setupRam rs m) 0x123fec8 64 = rs[7] ∧
      memLoad (setupRam rs m) 0x123fec0 64 = rs[6] := by
  refine ⟨?_,?_,?_⟩ <;>
    simp (disch := (unfold Separate; simp only [BitVec.reduceToNat]; omega)) only
      [setupRam,read_past,word64_at]

theorem KeepRec.loop {q : Addr} (h : KeepRec q) : LoopKeep q := by
  have := KeepRec.bounds h
  unfold LoopKeep
  omega

theorem GetcwdSaves.loop {rs : Direct.ProcessRun.Regs} {m n : Ram} (h : GetcwdSaves rs m)
    (f : Frame LoopKeep m n) : GetcwdSaves rs n := by
  have ld (a : Addr) (lo : 0x123fee8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) :
      memLoad n a 64 = memLoad m a 64 :=
    f.load ⟨by omega,by omega,fun _ l u => by unfold LoopKeep; omega⟩
  exact ⟨(ld _ (by decide) (by decide)).trans h.bx,(ld _ (by decide) (by decide)).trans h.r12,
    (ld _ (by decide) (by decide)).trans h.r13,(ld _ (by decide) (by decide)).trans h.r14,
    (ld _ (by decide) (by decide)).trans h.r15,(ld _ (by decide) (by decide)).trans h.bp,
    (ld _ (by decide) (by decide)).trans h.ret⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
