import Kernel.Proofs.FamilyExecSlotOwner
import Kernel.Proofs.EgressRunPassive

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d c : PlatformState} {k j n t u : Nat} {ip : Addr} {m r : Ram}

theorem ExecOwnerRam.queueWords (h : ExecOwnerRam m r) :
    Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨
      Direct.EgressRun.TxIndices p) m r := by
  have bounds : ∀ p, Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨
      Direct.EgressRun.TxIndices p → 0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
    intro p hp
    unfold RunService.CounterBytes Direct.EgressRun.TxIndices Window at hp
    omega
  refine Frame.trans ?_ (Frame.mono h ?_)
  · refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_)
      (by decide) ?_
    all_goals
      intro p hp lo hi
      have := bounds p hp
      simp only [BitVec.reduceToNat] at lo hi
      omega
  · intro p hp
    have := bounds p hp
    exact SlotModel.Workspace.input (.inl (by omega))

variable [Kernel.Proofs.NetworkConfig]

theorem ExecIndexed.ownerPlanQ (idx : ExecIndexed w e sig b i j a d.cpu.external t c)
    (v : ExecVectors w e sig b i j a n u d) (cut : CommitInput w e sig b k i ip j a) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) 7 t c
      (fun l f => (ExecRestoring w e sig b i j a d.cpu.external l f ∧ ExecSegCall i (view f)) ∧
        Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨
          Direct.EgressRun.TxIndices p) c.cpu.external f.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  obtain ⟨owned,cur⟩ := idx.checksFrom v cut
  have run := execOwnerCall idx.pc owned cur idx.regs idx.info
  have ram : ∀ {z y : View}, z.ram =
      memStore (memStore (view c).ram 0x20d1f8 0xffffffff#32) 0x123fe48 0x20185a#64 →
      Matches z y → ExecOwnerRam c.cpu.external y.ram := by
    intro z y eq mt
    have keep := mt.mem
    rw [eq] at keep
    exact keep
  have plan := idx.toExecKernelVisit.finishLeafPlanS here.boot run fun post mt =>
    ⟨((ram post.2 mt).frame i).mono (fun _ => .inl),(ram post.2 mt).breaks⟩
  apply plan.weaken
  rintro l f ⟨next,z,⟨call,eq⟩,mt⟩
  have kept := ram eq mt
  exact ⟨⟨⟨next,kept.context idx.context,kept.unowned,
    (idx.frame.mono fun _ hp => ExecRestoreBytes.reset hp).trans (kept.frame i)⟩,call.actual mt⟩,
    kept.queueWords⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
