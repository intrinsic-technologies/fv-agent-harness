import Kernel.Proofs.FamilyExecCommitSegmentPlan
import Kernel.Proofs.AssemblyVisitInvariant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (StartDetail ChangeDetail)
open Direct.RunGuardCold (ParkInstallTick)
open NetRun.DenialVisit (PassiveEffects VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k : Nat} {o : StepObs}

theorem ExecSegmentTick.change (v : Fin 16) (s : ExecSegmentTick w e sig k x y o) :
    ParkInstallTick e sig (ChangeDetail w e sig v) k x y o :=
  ⟨⟨⟨.inr s.1.1.1,s.1.1.2⟩,s.1.2⟩,s.2⟩

theorem ExecSegmentTick.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ExecSegmentTick w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  have ch := ExecSegmentTick.change 0 hit
  obtain ⟨strong,cpu⟩ := ParkInstallTick.checks (b := b) ch hb.1 hb.2.1 edge
  have acc := hit.2.accounts
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := hit.1.1.2.roles
  have clock := acc.mono (Q := SlotModel.NanoTime.Sys.clockBytes) fun _ hp => .inr (.inl hp)
  have pid := acc.mono (Q := Window 0x20d1f4 4) fun _ hp => .inl hp
  exact ⟨ParkInstallTick.site ch hb edge,clock,roles,pid,
    VisitInvariant.ordinary hb edge cpu strong.1.2 hit.1.1.1.priv.2 roles pid clock⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
