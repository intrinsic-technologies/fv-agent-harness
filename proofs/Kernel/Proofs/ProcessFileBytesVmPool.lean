import Kernel.Proofs.FamilyVmPhysMapPlan
import Kernel.Proofs.ProcessFilesPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserMap (frameBase dir idx)
open Kernel.Proofs.Direct.SlotModel.Selected (traceFrame frameHigh MapPhysTickS MapHugePhysTickS)
open Kernel.Proofs.Direct.SlotModel.UserImage (hugeBase)
open SlotModel.ProcessRun.ExecPre (pool_stable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {b a c : PlatformState} {o : StepObs} {s : Fin 16} {va : Addr} {i : Nat} {m : Ram}

theorem mapPool (hw : valid w) (hit : MapPhysTickS w e sig b s va k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  have tr := hit.1.1.1.1
  refine traceFrame tr ?_ (fun _ hp => pool_stable hw hp)
  intro q v mem hq
  have out := ProcessFiles.poolOutside hw hq
  obtain ⟨j,hj,eq,_⟩ := tr.trace.journal mem out.2 out.1.1
  obtain ⟨fb,_,top⟩ := frameHigh s va
  have dl := (dir va).isLt
  have il := (idx va).isLt
  have e1 := congrArg BitVec.toNat eq
  have e2 : (frameBase s va + bump j).toNat = (frameBase s va).toNat + j :=
    addr_sum _ _ (by omega)
  have lo : 47 * 2^30 ≤ (c6iMetalLayout.slotBase s).toNat := (c6iMetalLayout_slotBounds s).1
  have hi : q.toNat < 47 * 2^30 := hq.2
  omega

theorem hugePool (hw : valid w) (hit : MapHugePhysTickS w e sig b s i m k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  have tr := hit.1.1.1.1
  have fit := (Kernel.Proofs.Direct.UserImage.large_fit s i).mpr hit.2.2.2.2.2.2.2
  refine traceFrame tr ?_ (fun _ hp => pool_stable hw hp)
  intro q v mem hq
  have out := ProcessFiles.poolOutside hw hq
  obtain ⟨_,j,hj,eq,_⟩ := tr.trace.journal mem out.2 out.1.1
  obtain ⟨_,⟨_,lo,stop⟩,_⟩ := SlotMap.base2M_geometry s fit
  have first : (c6iMetalLayout.slotBase s).toNat ≤ (hugeBase s i).toNat :=
    Nat.le_trans (Nat.le_add_right _ _) lo
  have last : (hugeBase s i).toNat + hugePageSize ≤
      (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s := stop
  have bounds := (show ∀ u : Fin 16, (c6iMetalLayout.slotBase u).toNat +
    c6iMetalLayout.slotSize u ≤ 2^38 from by decide) s
  have e1 := congrArg BitVec.toNat eq
  have e2 : (hugeBase s i + bump j).toNat = (hugeBase s i).toNat + j :=
    addr_sum _ _ (by omega)
  have base : 47 * 2^30 ≤ (c6iMetalLayout.slotBase s).toNat := (c6iMetalLayout_slotBounds s).1
  have hi : q.toNat < 47 * 2^30 := hq.2
  omega

end Kernel.Proofs.Direct.ProcessFileBytes.Vm
