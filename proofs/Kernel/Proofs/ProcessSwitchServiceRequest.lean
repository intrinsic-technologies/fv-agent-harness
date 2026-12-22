import Kernel.Proofs.ProcessSwitchServiceScan
import Kernel.Proofs.PipeRetrySuspendFront
import Kernel.Proofs.ProcessSwitchServiceNet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i j q n num : Nat} {ip p : Addr}

theorem ServiceChange.request (d : ServiceChange e sig b i j p)
    (entry : PhysicalEntry LiveQueueVisits w e sig b i 0)
    (call : IssuedCall w e sig b i 0 n ip)
    (start : ProcessView.User (traceWith e sig b) i 0)
    (away : ProcessView.Away (traceWith e sig b) 0 i (j+1))
    (ij : i < j)
    (allowed : ProcessView.nr (traceWith e sig b) i ∈ [0,1,25,32,33,34,35])
    (req : Transport.request FsRun.lm pin (traceWith e sig b) q j num) : False := by
  obtain ⟨qj,caller,_,_,during⟩ := req
  have eq : q = i := by
    rcases Nat.lt_trichotomy q i with earlier | same | later
    · have bad := (during i earlier (Nat.le_of_lt ij)).1
      rw [start.1] at bad
      contradiction
    · exact same
    exact (away q later (by omega) ⟨caller.1,caller.2.1⟩).elim
  subst q
  have inside : ServiceInterval (traceWith e sig b) (i+1) j := by
    intro r ir rj
    obtain ⟨priv,⟨_,_,lo,_,all⟩,active,_⟩ := during r ir rj
    exact ⟨priv,active,(all r lo (Nat.le_refl _)).1⟩
  have group : ProcessView.nr (traceWith e sig b) i ∈ [0,1] ∨
      ProcessView.nr (traceWith e sig b) i = 25 ∨
      ProcessView.nr (traceWith e sig b) i ∈ [32,33,34,35] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed ⊢
    omega
  rcases group with io | exit | net
  · obtain ⟨m,a,im,mj,app,answer⟩ :=
      scalarServiceFront entry call io ij d.cov d.region d.excluded d.diff
    refine d.scan app ?_ mj (inside.tail im)
    rcases answer with done | ⟨saved,_⟩
    · exact .inl done
    exact saved.service io
  · exact d.diff (exitServiceByte entry call exit ij d.region fun r ir rj =>
      (inside r ir rj).2.2)
  obtain ⟨m,a,im,mj,app,done⟩ :=
    netServiceFront entry call net ij d.cov d.region d.excluded d.diff
  exact d.scan app (.inl done) mj (inside.tail im)

end Kernel.Proofs.Direct.ProcessSwitch
