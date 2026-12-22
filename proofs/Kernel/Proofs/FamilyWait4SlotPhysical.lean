import Kernel.Proofs.FamilyWait4SlotCase
import Kernel.Proofs.FamilyWait4Physical
import Kernel.Proofs.SysTransitionSlotEdgeGuard
import Kernel.Proofs.SysTransitionSlotReplayPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant PassiveAccess)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {D : Addr → Prop} {J J' : Addr → UInt8 → Prop} {b a c : PlatformState} {t j : Nat} {o : StepObs}
  {i : Fin 16}

theorem CodeCheck.dropWait
    (h : CodeCheck (fun _ => False) J w e sig (WithRx (WaitKcS C D J' w e sig)) t a c o) :
    CodeCheck (fun _ => False) J w e sig (WithRx (WaitKcP C e sig)) t a c o :=
  ⟨⟨h.1.1,⟨h.1.2.1.dropSlot,h.1.2.2⟩⟩,h.2⟩

theorem waitAccess (hb : Booted pin w e b)
    (span : Span e sig (WaitParkTickS w e sig b i) j (traceWith e sig b j) t (traceWith e sig b t))
    (edge : Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t))
    (hit : WaitParkTickS w e sig b i t (traceWith e sig b t) (traceWith e sig b (t+1))
      (obsWith e sig b t))
    (back : UserRun.TrapBacked (traceWith e sig b j).cpu.external) : PassiveAccess e sig b t :=
  edgeAccess (CodeCheck.control hit.1).1.priv.1
    (SlotEdge.protected hb rfl edge (WaitKcS.slotEdge hit.1.1.2.1) trivial
      (spanBacked (fun hit => (CodeCheck.control hit.1).1) span back))

end Kernel.Proofs.Direct.SlotModel.SysTransition
