import Kernel.Proofs.ProcessOutsideFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessFiles
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.SysTransition.Driver
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j n : Nat} {ip : Addr}

theorem selected (call : IssuedCall w e sig b j i n ip) {cost : Nat} {Q : View → View → Prop}
    (cert : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      Save.Proof cost (view a) (Q (view a))) :
    Resume.PrefixPlan e sig (WithMetadata (Prior (Framed.Prefix w e sig)))
      (j+1) (traceWith e sig b (j+1)) (fun l c =>
        ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
          AtDispatchEntry w e sig b j i ip k a ∧ Span e sig (Framed.Step w e sig) k a l c ∧
          SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
          ∃ z, Q (view a) z ∧ Matches z (view c)) := by
  obtain ⟨_,_,first⟩ := ProcessFiles.entry call
  apply (first.history.toPrefix.map (Q := WithMetadata (Prior (Framed.Prefix w e sig)))
    (fun _ _ _ _ _ s => ⟨⟨.inl s.1,
      (SlotModel.TrapLanding.Debug.Physical.priv s.1.1.1.1.1.1).1,s.2.2⟩,
      (Framed.entryFrame s.1).mono fun _ hp => FsRun.Records.input
        (FsRun.TableBytes.records (.inl hp))⟩)).bind
  rintro k a ⟨pre,_,ent⟩
  have plan := Save.fileFollow (k := k) (sig := sig) call.env ent.selected (cert ent) (.refl _)
  apply (plan.history.toPrefix.map (Q := WithMetadata (Prior (Framed.Prefix w e sig)))
    (fun _ _ _ _ _ s => ⟨⟨.inr s.1.1,s.1.1.1.1.1.request.kernel.priv.1,s.1.2.2⟩,s.2⟩)).weaken
  rintro t c ⟨steps,_,post⟩
  exact ⟨k,a,pre.map (fun _ _ _ _ _ h => .inl h.1.1.1),ent,steps.map (fun _ _ _ _ _ h => h.1.1),post⟩

theorem route : Route := by
  intro w e sig b j i n ip num call nr small
  subst num
  have plan := selected (Q := fun x z => ∃ y, SlotModel.SysTransition.Fresh i x y ∧
      SlotModel.SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae z)
    (cost := CopyGuard.Dispatch.freshCost (regRax (traceWith e sig b j).cpu).toNat) call
    (fun ent => Kernel.Proofs.OutsideFiles.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.dispatch
      ent.origin small)
  apply plan.weaken
  rintro _ _ ⟨k,a,pre,ent,body,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
  exact ⟨k,a,pre,ent,Framed.Step.path body,sel,kp,dk,x,y,fresh,hd,mt⟩

end Kernel.Proofs.Direct.ProcessOutside
