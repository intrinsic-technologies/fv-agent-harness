import Kernel.Proofs.ProcessOutsideForkChosen
import Kernel.Proofs.ProcessOutsideForkSuccess
import Kernel.Proofs.ProcessOutsidePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.OutsideForkChosen.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (forkChosenLocal)
open Kernel.Proofs.OutsideForkSuccess.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (forkSuccessQueue)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem forkRow : Row (fun r => r = 22) := by
  intro w e sig b k i n ip t ent call acc _ lt
  have nr : regRax (traceWith e sig b k).cpu = 22 := BitVec.eq_of_toNat_eq (by rw [acc]; rfl)
  by_cases closed : ProcessRun.field (traceWith e sig b k) i ProcessRun.lm.procCanForkOff = 0
  · exact ofFilePlan ent lt (answerPlan (r := 0xffffffffffffffff) (cost := 201) ent call
      (by decide) fun src => Fork.Route.forkDeniedAnswer src nr closed)
  by_cases full : SlotModel.ProcessRun.pidFull (traceWith e sig b k).cpu.external
  · exact ofFilePlan ent lt (Fork.full ent call nr closed full)
  have bound : Direct.LoaderBoundary.PidBound (traceWith e sig b k).cpu.external := by
    have same : memLoad (traceWith e sig b (k+1)).cpu.external 0x20d1f4 32 =
        memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
      ent.log.frame.load (n := 32) ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        left
        change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
        omega⟩
    have next := ent.pid.bound
    unfold Direct.LoaderBoundary.PidBound at next ⊢
    rw [same] at next
    exact next
  have dormant := ent.prior.2.1.1.1.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
  obtain ⟨_,_,scan⟩ := forkChosenLocal ent.here ent.src ent.log call nr closed full bound
  let P : Check := fun k a _ _ => Fork.test e sig k a
  have plan : Resume.PrefixPlan e sig P (k+1) (traceWith e sig b (k+1))
      (Assembly.Slice.AnswerStop w e sig b k i) := by
    apply (scan.toPrefix.map (Q := P) (fun _ _ _ _ _ h => h.2)).bind
    rintro l f (⟨ready,_,_⟩ | ⟨ready,_,_⟩ | hand)
    · exact .here ⟨_,ready⟩
    · exact .here ⟨_,ready⟩
    obtain ⟨_,_,_,_,_,_,finish⟩ := forkSuccessQueue ent.here ent.src ent.log call dormant hand
    exact (finish.toPrefix.map (Q := P) (fun _ _ _ _ _ h => h.2)).weaken fun h => ⟨_,h.1⟩
  exact fromPlan ent lt plan (Preserves.of_step fun edge h => Fork.update (h _ _ edge))
    (fun _ stop => .answer stop)

end Kernel.Proofs.Direct.ProcessOutside
