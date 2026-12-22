import Kernel.Proofs.FamilyExecCommitDispatch
import Kernel.Proofs.EgressRunPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.Selected (InodeLoadPost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t : Nat} {p : Addr} {x y z u : View} {m r : Ram}

abbrev ExecLoadQueueBytes (p : Addr) : Prop :=
  Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecLoadQueueBytes.bounds (hp : ExecLoadQueueBytes p) :
    0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
  unfold ExecLoadQueueBytes RunService.CounterBytes EgressRun.TxIndices Window at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecLoadQueueBytes.input (hp : ExecLoadQueueBytes p) : Inputs p := by
  have := ExecLoadQueueBytes.bounds hp
  exact .inl (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecLoadQueueBytes.unmap (hp : ExecLoadQueueBytes p) (i : Fin 16) :
    Direct.RoleLoader.OutsideUnmap i 0x123fe40 p := by
  have := ExecLoadQueueBytes.bounds hp
  have := (SlotInit.bounds i 3 (by decide)).1
  unfold Direct.RoleLoader.OutsideUnmap Direct.UserMap.leaves Window
  rw [Direct.UserMap.count_nat]
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecLoadQueueBytes.load (hp : ExecLoadQueueBytes p) (i : Fin 16) :
    Direct.ProcRecovery.Load.outside i 0x123fe40 p := by
  have := ExecLoadQueueBytes.bounds hp
  have := (BootPT.slot_bounds i).1
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  unfold Direct.ProcRecovery.Load.outside Direct.ProcRecovery.Load.entries
    Direct.ProcRecovery.Load.data Window
  rw [Direct.UserMap.count_nat]
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execUnmapQueueFrame (call : Direct.RoleLoader.ElfCall i 0x123fe40 0x201c36 x z)
    (mt : Matches z y) : Frame ExecLoadQueueBytes x.ram y.ram :=
  (call.frame.mono fun _ hp => ExecLoadQueueBytes.unmap hp i).trans
    (mt.mem.mono fun _ hp => ExecLoadQueueBytes.input hp)

theorem ExecUnmapped.queueFrame (h : ExecUnmapped w e sig b i l c t d) :
    Frame ExecLoadQueueBytes c.cpu.external d.cpu.external := by
  obtain ⟨_,call,mt⟩ := h.caller
  exact execUnmapQueueFrame call mt

omit [Kernel.Proofs.NetworkConfig] in
theorem execElfQueueFrame (post : InodeLoadPost i 0x123fea8 x z) (mt : Matches z y) :
    Frame ExecLoadQueueBytes x.ram y.ram :=
  ((execElfFrame post).mono fun _ hp => ExecLoadQueueBytes.load hp i).trans
    (mt.mem.mono fun _ hp => ExecLoadQueueBytes.input hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem execLoadQueueStore (v : Addr) (lo : 0x123fe40 ≤ p.toNat)
    (hi : p.toNat + 8 ≤ 0x123fea0) (fr : Frame ExecLoadQueueBytes m r) :
    Frame ExecLoadQueueBytes m (memStore r p v) := by
  refine Frame.afterWrite _ _ _ fr (by omega) ?_
  intro q hq start _
  have := ExecLoadQueueBytes.bounds hq
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecFirstCall.queueFrame (h : ExecFirstCall i m z) (mt : Matches z (view f)) :
    Frame ExecLoadQueueBytes m f.cpu.external := by
  have stores : Frame ExecLoadQueueBytes m z.ram := by
    rw [h.ram]
    exact execLoadQueueStore _ (by decide) (by decide)
      (execLoadQueueStore _ (by decide) (by decide) (.refl _))
  exact stores.trans (mt.mem.mono fun _ hp => ExecLoadQueueBytes.input hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecExitCall.queueFrame (h : ExecExitCall i m z) (mt : Matches z (view f)) :
    Frame ExecLoadQueueBytes m f.cpu.external := by
  have store : Frame ExecLoadQueueBytes m z.ram := by
    rw [h.ram]
    exact execLoadQueueStore _ (by decide) (by decide) (.refl _)
  exact store.trans (mt.mem.mono fun _ hp => ExecLoadQueueBytes.input hp)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
