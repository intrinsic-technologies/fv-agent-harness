import Kernel.Proofs.FamilyForkSaveRx
import Kernel.Proofs.AssemblyVisitInvariant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.Schedule.Family (Ctl Rx SaveP passive_keep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {p : Fin 16}

theorem SaveRx.preserve (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : Ctl (Rx (SaveP w e sig p)) k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    VisitInvariant w e sig b k (traceWith e sig b k) →
      VisitInvariant w e sig b (k+1) (traceWith e sig b (k+1)) := by
  have park := Schedule.Family.SaveP.park he hb.1 edge ⟨h.1.1,h.2⟩ b
  have fr := h.1.1.2.2.1
  exact VisitInvariant.ordinary hb edge park.2.2.2.2.1 park.2.1 h.1.1.1.priv.2
    (fr.mono fun _ hp => passive_keep hb.1 p (.inl (.inr hp)))
    (fr.mono fun _ hp => passive_keep hb.1 p (.inr (.inl hp)))
    (fr.mono fun _ hp => passive_keep hb.1 p (.inr (.inr (.inl hp))))

theorem SaveRx.visitEffects (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : Ctl (Rx (SaveP w e sig p)) k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k :=
  SaveRx.effects he hb edge h (SaveRx.preserve he hb edge h)

end Kernel.Proofs.Direct.NetRun.DenialVisit
