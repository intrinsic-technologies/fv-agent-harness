import Kernel.Proofs.RunMacCuts
import Kernel.Proofs.EgressRunHistory
import Kernel.Proofs.NicAdminMacPartial
import Kernel.Proofs.NicBarObservation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry NicAdmin
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x d a c y z f g : PlatformState} {i j k l u t v : Nat}

theorem attrHistory (hb : Booted pin w e b) (cur : RunMac.Cursor w e sig b i a)
    (hist : NicAdmin.History w e sig b i a) (idle : FlowCert.AdminIdle a.nic.dev)
    (head : a.nic.dev.adminHead = 2) (ok : a.nic.dev.ctrl.failed = false)
    (good : w.deviceMac.isValidUnicast = true)
    (path : Span e sig (Mac.Copy.Logged w e sig b) i a j c) :
    NicBar.FlagZero (traceWith e sig b) j ∧ ∀ t < j, MacLog.Checks w e sig b t := by
  have phase : EgressRun.CopyPhase w e sig b i 0 :=
    .ofFresh cur.fresh (by rw [hist.state]; exact hist) (by rw [hist.state]; exact head)
      (by rw [hist.state]; exact ok) good
  refine (path.fold (fun k y => traceWith e sig b k = y ∧ FlowCert.AdminIdle y.nic.dev ∧
    (∃ n, EgressRun.CopyPhase w e sig b k n) ∧ NicBar.FlagZero (traceWith e sig b) k ∧
    ∀ t < k, MacLog.Checks w e sig b t)
    ⟨hist.state,idle,⟨0,phase⟩,fun _ le => (cur.fresh.cut hb le).off,cur.fresh.checked⟩ ?_).2.2.2
  rintro k y z o ⟨state,atY,⟨_,pre⟩,off,checks⟩ edge step
  obtain ⟨now,m,post⟩ := step.next edge pre hb.1 state atY
  have dev := atY.step edge step.1.1.tracked.quiet.2.2
  refine ⟨(edge.actual state pre.admin.covers).2.1,dev.symm ▸ atY,⟨m,post⟩,?_,?_⟩
  · intro t le
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact off t (Nat.le_of_lt_succ lt)
    · exact post.cursor.off
  · intro t lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
    · exact checks t earlier
    · exact now

end Kernel.Proofs.Direct.RunGuardCold
