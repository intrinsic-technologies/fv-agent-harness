import Kernel.Proofs.ProcessFilePoolStat
import Kernel.Proofs.ProcessOutsideDents

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Dents
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.FsRun.FamilyFiles
open SlotModel.FsRun.FamilyFiles.VisitStatPath (VTick OutStepS)
open SlotModel.SysTransition (PhysKeep WithRx)
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem high (lo : 0x62a9e2 ≤ p.toNat) : ¬ Stat.Keep p := by
  rintro (old | tables)
  · exact PhysKeep.not_high lo old
  have := tables.records.2
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) : ¬ Stat.Keep p := by
  rintro (old | tables)
  · exact PhysKeep.not_buffer lo hi old
  have := tables.records.2
  omega

variable {B : Check} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {base a c : PlatformState} {k n : Nat} {i : Fin 16} {Q : View → Prop} {o : StepObs}

abbrev Raw (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) :=
  WithRx (SlotModel.NanoTime.Sys.WithControl
    (SlotModel.HighCert.KernelCode.Checked (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig
      (SlotModel.HighCert.TameCheckS (i ≠ 0) Stat.Keep (fun _ => False)
        (SlotModel.UserCopy.Bulk.slotStores true i) w e sig)))

theorem service (hit : Raw w e sig i k a c o) : Stat.Raw w e sig i k a c o :=
  ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩

def Output (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) : Check :=
  fun t a c o => OutStepS w e sig i t a c o ∧ Stat.Step t a c o

theorem vOutPlanS (handler : SlotModel.KernelHandler w e sig)
    (rd : SlotModel.HighCert.Ready w e a) (kc : SlotModel.KernelState a)
    (hm : restricted w a.cpu.external) (ne : i ≠ 0)
    (sub : ∀ {t u v obs}, Output w e sig i t u v obs → B t u v obs)
    (cert : SlotModel.HighCert.ATrackS w (i ≠ 0) Stat.Keep (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view a) Q) :
    Resume.PlanCost e sig (VTick B w e sig base) n k a (fun l c =>
      SegEnd w e sig base k a l c ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have root : OutRoot i a := fun zero => (ne zero).elim
  have path := (SlotModel.HighCert.ATrackS.follow (i := k) cert
    (SlotModel.UserCopy.Bulk.slotStores.protects rd.world true i)
    handler rd kc (.refl _) (.refl _) Direct.HighCert.Policy.none trivial
    (fun h => Stat.pause h)).weaken fun h => h.2
  have keep := SlotModel.SysTransition.costCarry
    (H := fun _ z => restricted w z.cpu.external ∧ OutRoot i z)
    (X := VTick B w e sig base) path.history ⟨hm,root⟩ (by
      intro t u v obs _ hit old
      have rich := outPromote (Stat.raw (service hit)) old.2
      have trace := hit.1.1.1
      refine ⟨⟨sub ⟨⟨rich,ne,SlotModel.HighCert.slotEdgeK_of hit⟩,Stat.frame rd.world (service hit)⟩,
        outPaired base rd.world rich old.1⟩,trace.retain old.1,?_⟩
      intro zero v' act
      rw [trace.root] at act
      exact old.2 zero v' act)
  refine (keep.map (Q := VTick B w e sig base) fun _ _ _ _ _ hit => hit.2).history.weaken ?_
  rintro l c ⟨body,_,⟨raw,_,res⟩,_⟩
  exact outSeg base (raw.map fun _ _ _ _ _ hit => Stat.raw (service hit))
    (body.map fun _ _ _ _ _ hit => VTick.tick hit) res

end Kernel.Proofs.Direct.ProcessFilePool.Dents
