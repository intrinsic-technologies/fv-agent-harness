import Kernel.Proofs.ProcessFilesRefusal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep Fresh Handler)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j n num : Nat} {ip : Addr}

def Routed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (num : Nat) : Resume.Post := fun l c =>
  ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧
    Span e sig (SlotModel.SysTransition.History.Step w e sig) k a l c ∧
    SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
    ∃ x y, Fresh i (view a) y ∧ SlotModel.SysTransition.Handler y num 0x200cae x ∧ Matches x (view c)

open SlotModel.SysTransition.Driver

theorem route (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = num) (small : num < 34) :
    Resume.PrefixPlan e sig (Prior (Framed.Prefix w e sig)) (j+1) (traceWith e sig b (j+1))
      (Routed w e sig b j i ip num) := by
  obtain ⟨_,_,first⟩ := entry call
  apply (first.history.toPrefix.map (Q := Prior (Framed.Prefix w e sig))
    (fun _ _ _ _ _ s => ⟨.inl s.1,
      (SlotModel.TrapLanding.Debug.Physical.priv s.1.1.1.1.1.1).1,s.2.2⟩)).bind
  rintro k a ⟨pre,_,ent⟩
  have cert := Framed.FilePC.dispatch ent.origin (by rw [nr]; exact small)
  have plan := Framed.FilePC.follow (k := k) (sig := sig) call.env ent.selected cert (.refl _)
  apply (plan.history.toPrefix.map (Q := Prior (Framed.Prefix w e sig))
    (fun _ _ _ _ _ s => ⟨.inr s.1,s.1.1.1.1.request.kernel.priv.1,s.2.2⟩)).weaken
  rintro l c ⟨steps,_,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
  rw [nr] at hd
  exact ⟨k,a,pre.map (fun _ _ _ _ _ h => .inl h.1.1.1),ent,
    Framed.Step.path (steps.map fun _ _ _ _ _ h => h.1),sel,kp,dk,x,y,fresh,hd,mt⟩

end Kernel.Proofs.Direct.ProcessFiles
