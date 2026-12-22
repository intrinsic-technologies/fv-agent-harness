import Kernel.Proofs.FamilyFilesDentsEdges
import Kernel.Proofs.FamilyFilesDentsScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {slot : Fin 16} {j k : Nat} {x y : View}
    {m r s : Ram} {rs : Direct.ProcessRun.Regs} {n : BitVec 16}

def dentsHold (p : Addr) := Inputs p ∧ ¬ Window 0x1220000 0x1fec8 p ∧ ¬ Window 0x629980 4096 p

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsBase.after (h : DentsBase rs m n r) (fr : Frame dentsHold r s) :
    DentsBase rs m n s := by
  have save (p : Addr) (lo : 0x123fec8 ≤ p.toNat) (hi : p.toNat + 8 ≤ 0x1240000) :
      memLoad s p 64 = memLoad r p 64 := by
    apply fr.load
    refine ⟨by omega,by omega,fun q l u =>
      ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),?_,?_⟩⟩
    all_goals unfold Window; omega
  refine ⟨⟨(save _ (by decide) (by decide)).trans h.saved.dst,
    (save _ (by decide) (by decide)).trans h.saved.file,
    (save _ (by decide) (by decide)).trans h.saved.bx,
    (save _ (by decide) (by decide)).trans h.saved.stride,
    (save _ (by decide) (by decide)).trans h.saved.ret⟩,
    (save _ (by decide) (by decide)).trans h.proc,?_,h.frame.trans (fr.mono ?_)⟩
  · rw [save 0x123fec8 (by decide) (by decide)]
    exact h.limit
  · rintro p ⟨input,free,buf⟩
    refine ⟨input,fun rng => free (.inl ?_),buf⟩
    unfold Window at rng ⊢
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsLoop.transfer (h : DentsLoop rs m n j x) (mt : Matches x y) :
    DentsLoop rs m n j y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.bp],by rw [mt.regs,h.count],
    h.bounded,h.base.after (mt.mem.mono fun _ hp => hp.1)⟩

def DentsFound (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j k : Nat) (a : PlatformState) : Resume.Post :=
  fun t c => SegEnd w e sig b k a t c ∧ Frame Inputs (view a).ram (view c).ram ∧
    DentsChoice j (view c)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
