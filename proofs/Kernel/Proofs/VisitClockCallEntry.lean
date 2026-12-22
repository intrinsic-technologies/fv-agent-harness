import Kernel.Proofs.VisitClockCallFinish
import Kernel.Proofs.VisitClockCallRoute
import Kernel.Proofs.VisitRandomCallLocalPlan
import Kernel.Proofs.FamilyVectorsPollSteps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ClockRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh IssuedCall PidStep)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {i : Fin 16} {ip : Addr} {j k l n : Nat} {x y : View} {o : StepObs}

theorem entryPlan (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 32) :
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
    (routedClockGettime ent.origin nr) (.refl _)).history.map (Q := SysTransition.Driver.Framed.Prefix w e sig)
    fun _ _ _ _ _ t => .inr t).weaken
  rintro l c ⟨hist,lo,sel,kp,dk,x,run,mt⟩
  exact ⟨k,a,pre,lo0,ent,SysTransition.Driver.Framed.Step.path hist,lo,sel,kp,dk,x,run,mt⟩

theorem traceTicks (hb : Booted pin w e b)
    (run : Span e sig (RunEdge w e sig) 0 b k (traceWith e sig b k)) :
    (traceWith e sig b k).stepNum = k ∧ (traceWith e sig b k).tsc = e.clock.sample k :=
  run.fold (fun q v => v.stepNum = q ∧ v.tsc = e.clock.sample q)
    ⟨(Kernel.Proofs.Direct.entry hb).step,(Kernel.Proofs.Direct.entry hb).ticks⟩
    (fun _ _ _ _ prev move _ => move.clock prev.1 prev.2)

theorem checkedOutside (s : SlotModel.KernelChecked w e sig k a c o) :
    Frame (SlotModel.NanoTime.outside w) a.cpu.external c.cpu.external := by
  rcases s with irq | ⟨_,ret⟩
  · exact irq.stable.mono fun _ hp => hp.1
  · obtain ⟨_,issue,svc⟩ := ret.bus
    have frame := issue.frame
    rw [(raised_fields (sig k) a).2.2.2.2.1] at frame
    exact (frame.mono fun _ hp => hp.2).trans (svc.frame.mono fun _ hp => hp.1.2)

omit [Kernel.Proofs.NetworkConfig] in
theorem slot_outsideCall (v : Fin 16) {p : Addr} (hp : (c6iMetalLayout.slotRange v).contains p) :
    SysTransition.OutsideCall i p := by
  have high := (UserState.slot_high hp).1
  unfold SysTransition.OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem protected_outsideCall {p : Addr} (hp : UserState.Protected p) :
    SysTransition.OutsideCall i p := by
  have := i.isLt
  unfold SysTransition.OutsideCall OutsideTF Window
  rw [procTF_nat]
  rcases hp with pt | ds
  · unfold BootPT.area at pt; omega
  · unfold Descriptors.Area at ds; omega

theorem slotsAt (hw : valid w) (fresh : Fresh i (view a) y)
    (steps : Span e sig (SlotModel.KernelChecked w e sig) k a l c) (v : Fin 16) :
    Frame (c6iMetalLayout.slotRange v).contains y.ram (view c).ram := by
  have back : Frame (c6iMetalLayout.slotRange v).contains y.ram (view a).ram :=
    fun p hp => (fresh.frame p (slot_outsideCall v hp)).symm
  have fwd : Frame (SlotModel.NanoTime.outside w) a.cpu.external c.cpu.external :=
    steps.fold (fun _ z => Frame (SlotModel.NanoTime.outside w) a.cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ prev _ s => prev.trans (checkedOutside s)
  exact back.trans (fwd.mono fun p hp => SlotModel.NanoTime.slot_outside hw v p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem stack_sp (fresh : Fresh i (view a) y) : y.regs[4] = (0x123fed8 : Addr) + 64 := by
  rw [fresh.spAt]
  decide

end Kernel.Proofs.Direct.SlotModel.ClockRow
