import Kernel.Proofs.VisitDescriptorPipe2Plan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
open Kernel.Proofs.Direct.NetRun (Ledger Calibrated)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j l n t nr : Nat} {i : Fin 16} {V : Resume.Post} {T : Check}

theorem physCarry (hb : Booted pin w e b) (cv : CoveredPrefix e sig b l)
    (root : (traceWith e sig b l).cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (back : UserRun.TrapBacked (traceWith e sig b l).cpu.external)
    (req : i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l nr)
    (proj : ∀ {t a c o}, T t a c o → PhysEv w e sig b t a c o)
    (span : Span e sig T l (traceWith e sig b l) t (traceWith e sig b t)) :
    (traceWith e sig b t).cpu.CR3 = c6iMetalLayout.slotPml4 i ∧
      UserRun.TrapBacked (traceWith e sig b t).cpu.external ∧
      (i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j t nr) := by
  have kept := span.fold (fun _ z => z.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧
      UserRun.TrapBacked z.cpu.external) ⟨root,back⟩ (by
    rintro u x y o ⟨cr,bk⟩ edge hit
    rcases proj hit with ⟨P,s⟩ | ⟨_,_,bc,_,_,_,_⟩
    · exact ⟨s.1.1.kernel.root.trans cr,
        fun p tp => SlotModel.HighCert.replayPresent edge s.1.1.kernel.replays p (bk p tp)⟩
    · exact ⟨(CodeCheck.control bc).1.kept.root.trans cr,
        SysTransition.TrapSecure.trapBacked (CodeCheck.control bc).1 bk⟩)
  refine ⟨kept.1,kept.2,fun z => RunGuardCold.Fresh.VisitRead.requestSpan cv rfl (req z) span ?_⟩
  intro u x y o hit
  rcases proj hit with ⟨P,s⟩ | ⟨_,_,bc,_,_,_,_⟩
  · exact ⟨s.1.1.frame.mono fun _ hp => .inr (.inl hp),s.1.1.kernel.root,s.1.1.kernel.priv.2⟩
  · have step := (CodeCheck.control bc).1
    have fr := PipeEffects.frame hb.1 step
      (fun p v mem hp => (CodeCheck.check bc).1.1.1.1 p v mem (PhysKeep.ofPassive hp))
    exact ⟨fr.mono fun _ hp => .inl hp,step.kept.root,step.priv.2⟩

theorem physLift (hb : Booted pin w e b) (cv : CoveredPrefix e sig b l)
    (dev : Assembly.Device w e sig b l (traceWith e sig b l))
    (reg : RunService.Registration e sig b l (traceWith e sig b l))
    (ledger : Ledger w e sig b l) (cal : Calibrated e sig b l (traceWith e sig b l))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) l)
    (root : (traceWith e sig b l).cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (back : UserRun.TrapBacked (traceWith e sig b l).cpu.external)
    (req : i = 0 → Transport.request FsRun.lm pin (traceWith e sig b) j l nr)
    (path : Resume.PlanCost e sig T n l (traceWith e sig b l) V)
    (proj : ∀ {t a c o}, T t a c o → PhysEv w e sig b t a c o)
    (rows : ∀ {t}, Span e sig T l (traceWith e sig b l) t (traceWith e sig b t) →
      T t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) → RowsAt e sig b t) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n l (traceWith e sig b l) V := by
  refine passivePlan hb cv dev reg ledger cal held path ?_ ?_
  · intro k a c o hit
    rcases proj hit with ⟨P,s⟩ | ⟨_,_,_,park,_,_,_⟩
    · exact Leaf.checked hb.1 s
    · exact ⟨park.strong,park.1.2.2.2.2.1⟩
  intro k cov span edge hit
  rcases proj hit with ⟨P,s⟩ | ⟨i',J,bc,park,_,nic,r0⟩
  · exact Leaf.effectsRows (rows span hit) hb edge s (Leaf.preserve hb edge s)
  obtain ⟨cr,bk,live⟩ := physCarry hb cv root back req proj span
  refine physEffects hb edge (CodeCheck.dropReadsX (CodeCheck.dropSlot bc)) park.1 nic ?_
  by_cases z : i' = 0
  · have zero : i = 0 := (r0 z i (by rw [cr]; exact Direct.Schedule.active_slot i))
    exact PassiveAccess.request (live zero)
  exact edgeAccess (CodeCheck.control bc).1.priv.1
    (SlotEdge.protected hb rfl edge (CodeCheck.slotEdge bc) z bk)

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh
