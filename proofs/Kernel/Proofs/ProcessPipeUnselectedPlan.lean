import Kernel.Proofs.ProcessPipeUnselectedRead
import Kernel.Proofs.ProcessPipeUnselectedStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

theorem scalarPlan : ScalarPlans := by
  intro w e sig b u a i wr sp ret he sim cov actual ready seg kc src
  cases wr
  case true =>
    obtain ⟨n,pos,plan⟩ := writeVisitPlan (j := u) (sig := sig) (C := i ≠ 0) he
      ready.world id src ready seg kc
    exact ⟨n,pos,plan.map (Q := ScalarEdge w e sig a i true) fun _ _ _ _ _ step =>
      scalarWriteStep ready.world step⟩
  case false =>
    simp only [ScalarSource, Bool.false_eq_true, ↓reduceIte] at src
    obtain ⟨h,st,ctx,fs,arg,hret⟩ := src
    rcases SysRead.Secure.readOrPipe (C := i ≠ 0) ready.world id h st ctx fs arg with
      ⟨n,cert⟩ | ⟨o,q,used,kind,obj⟩
    · have pos : 0 < n := by
        cases n with
        | zero =>
          cases cert with
          | done out => exact absurd (out.back.pc.symm.trans h.pc) hret
        | succ => omega
      have run := followCodeXK (I := fun _ _ => True) (i := u)
        (ATrackC.trapCodeX (e := e) (sig := sig) cert) (SlotModel.Trap.handler (sig := sig) he)
        ready seg (.refl _) (.refl _) (UserCopy.Bulk.slotStores.protects ready.world true i)
        Direct.HighCert.Policy.none trivial
        (fun pause => TameKcR.pause pause fun _ hp => PhysKeep.nmi hp) kc
      exact ⟨n,pos,(run.map (Q := ScalarEdge w e sig a i false)
        fun _ _ _ _ _ step => scalarQuiet ready.world step).weaken fun out =>
          ⟨out.1.2,out.2⟩⟩
    rcases readReceiptPlan (p := q) (C := i ≠ 0) he ready seg id sim cov actual h st ctx arg
        hret kc used kind obj with ⟨empty,n,pos,run⟩ | ⟨_,n,pos,run⟩
    · exact ⟨n,pos,(run.map (Q := ScalarEdge w e sig a i false)
        fun _ _ _ _ _ step => scalarEmptyStep ready.world empty step).weaken
          fun out => emptyOutput out⟩
    exact ⟨n,pos,(run.map (Q := ScalarEdge w e sig a i false)
      fun _ _ _ _ _ step => scalarDataStep ready.world used kind obj step).weaken
        fun out => dataOutput out⟩

end Kernel.Proofs.Direct.ProcessPipeCall
