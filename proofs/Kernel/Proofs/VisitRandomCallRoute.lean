import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.SlotTimeDispatch

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked Safe.tail208438
slot_driver_framed Safe.tail208438
slot_driver_checked Safe.routeGetrandom
slot_driver_framed Safe.routeGetrandom
slot_driver_checked Safe.callGetrandom
slot_driver_framed Safe.callGetrandom

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh Origin IssuedCall PidStep
  number)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {s : TraceStates} {i : Fin 16} {ip : Addr} {j n : Nat} {x : View}

theorem routedGetrandom (o : Origin s j i ip x) (nr : regRax (s j).cpu = 33) :
    SysTransition.Driver.Framed.Safe.Proof 183 x (fun u =>
      ∃ y, Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 21) (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x208438 (number y) 10 :=
    num.symm ▸ SysTransition.Driver.Framed.Safe.routeGetrandom
  apply AvoidCert.bind (k := 2)
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  have other : SysTransition.extra y z := fun eq => by rw [num] at eq; contradiction
  apply (SysTransition.Driver.Framed.Safe.callGetrandom f.toCaller h.toArgs other h.pc).weaken
  intro u hd
  refine ⟨y,f,?_⟩
  rw [nr]
  exact hd

theorem entryPlan (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 33) :
    ∃ c0, Resume.PlanCost e sig (SysTransition.Driver.Framed.Prefix w e sig) (c0+183) (j+1)
      (traceWith e sig b (j+1)) (fun l c => ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        j+1+c0 ≤ k ∧ AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (SysTransition.History.Step w e sig) k a l c ∧ k+183 ≤ l ∧
        SlotModel.Selected w e i c ∧ Kept a c ∧ DataKept a c ∧
        ∃ x, (∃ y, Fresh i (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x) ∧
          Matches x (view c)) := by
  have he := call.env
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  refine ⟨c0,(first.history.map (Q := SysTransition.Driver.Framed.Prefix w e sig)
    fun _ _ _ _ _ hit => Or.inl hit).bind ?_⟩
  rintro k a ⟨pre0,lo0,ent⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  apply ((SysTransition.Driver.Framed.follow (k := k) (sig := sig) he ent.selected
    (routedGetrandom ent.origin nr) (.refl _)).history.map (Q := SysTransition.Driver.Framed.Prefix w e sig)
    fun _ _ _ _ _ t => .inr t).weaken
  rintro l c ⟨hist,lo,sel,kp,dk,x,run,mt⟩
  exact ⟨k,a,pre,lo0,ent,SysTransition.Driver.Framed.Step.path hist,lo,sel,kp,dk,x,run,mt⟩

end Kernel.Proofs.Direct.SlotModel.RandomRow
