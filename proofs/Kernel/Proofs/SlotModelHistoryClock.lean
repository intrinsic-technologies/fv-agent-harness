import Kernel.Proofs.SlotModelHistoryAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n m : Nat} {a b c : PlatformState} {i : Fin 16} {ip r : Addr}
  {o : StepObs} {Q : View → Prop}

def deliveries (s : TraceStates) : Nat → Nat
  | 0 => 0
  | t+1 => deliveries s t + if !(s t).cpu.Event_Blocked.NMI_BLOCKED &&
      (s (t+1)).cpu.Event_Blocked.NMI_BLOCKED then 1 else 0

omit [Kernel.Proofs.NetworkConfig] in
theorem deliveries.step (s : TraceStates) (t : Nat) :
    deliveries s (t+1) = deliveries s t + if !(s t).cpu.Event_Blocked.NMI_BLOCKED &&
      (s (t+1)).cpu.Event_Blocked.NMI_BLOCKED then 1 else 0 := rfl

theorem Step.delivers (hit : Step w e sig l a c o) (go : Resume.Eligible sig l a) :
    Resume.Delivered a c := by
  rcases hit.request.kernel with irq | ⟨_,ret⟩
  · cases irq with
    | enter p => exact p.trip.block
    | leave p => exact (p.trip.noNested.1 go).elim
  exact (ret.clear go.1).elim

structure Timed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a : PlatformState) (n : Nat) (Q : View → Prop)
    (m l : Nat) (c : PlatformState) : Prop where
  cursor : Cursor w e a Q m l c
  state : traceWith e sig b l = c
  covered : CoveredPrefix e sig b l
  clock : k + n + 2 * deliveries (traceWith e sig b) l =
    l + m + 2 * deliveries (traceWith e sig b) k

theorem timedNormal :
    Resume.Normal e sig (Step w e sig) (Resume.Eligible sig) (Timed w e sig b k a n Q)
      (fun x y => x = y+1) (fun x => x = 0) := by
  intro m l c h more blocked
  obtain ⟨v,d,obs,mv,edge,chk,after,carry⟩ := normal h.cursor more blocked
  obtain ⟨cov,atD,_⟩ := edge.actual h.state h.covered
  refine ⟨v,d,obs,mv,edge,chk,⟨after,atD,cov,?_⟩,carry⟩
  have same : deliveries (traceWith e sig b) (l+1) = deliveries (traceWith e sig b) l := by
    simp [deliveries,atD,after.1.free]
  rw [same]
  have := h.clock
  omega

theorem timedPauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Step w e sig) (Resume.Eligible sig) (Timed w e sig b k a n Q)
      (fun x => x = 0) := by
  intro m l c h more go
  obtain ⟨t,d,det,after,spent⟩ := pauses he h.cursor more go
  obtain ⟨cov,atD,_⟩ := det.span.traced h.state h.covered
  refine ⟨t,d,det,⟨after,atD,cov,?_⟩,spent⟩
  cases det with
  | one _ first =>
    exact Bool.noConfusion (after.1.free.symm.trans (first.delivers go).2)
  | two edge first _ _ =>
    have delivered := first.delivers go
    have atMid := (edge.actual h.state h.covered).2.1
    have count : deliveries (traceWith e sig b) (l+2) =
        deliveries (traceWith e sig b) l + 1 := by
      simp [deliveries,h.state,atMid,delivered.1,delivered.2]
    rw [count]
    have := h.clock
    omega

theorem getpidTimed (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e) (nr : regRax (traceWith e sig b j).cpu = 31) :
    Resume.PlanCost e sig (Step w e sig) 202 k a (fun l c =>
      Scheduled w e sig b j i ip k a 202 (pid (traceWith e sig b) j i) l c ∧
      l + 2 * deliveries (traceWith e sig b) k =
        k + 202 + 2 * deliveries (traceWith e sig b) l) := by
  let P := Answer i (view a) (pid (traceWith e sig b) j i)
  have start : Timed w e sig b k a 202 P 202 k a :=
    ⟨⟨src.selected.ready,src.selected.kernel,.refl _,.refl _,_,getpidAnswer src.origin nr,
      .refl _⟩,src.state,src.covered,rfl⟩
  have plan : Resume.PlanCost e sig (Step w e sig) 202 k a (Timed w e sig b k a 202 P 0) := by
    refine .segment (Inv := Timed w e sig b k a 202 P) (G := Resume.Eligible sig)
      (Next := fun x y => x = y+1) (Done := fun x => x = 0) start timedNormal (timedPauses he)
      id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl result
    exact result
  apply plan.history.weaken
  rintro l c ⟨path,len,done⟩
  refine ⟨?_,done.clock.symm⟩
  obtain ⟨post,sc,keep,data,y,fin,mt⟩ := done.cursor
  have q : Answer i (view a) (pid (traceWith e sig b) j i) y := by
    cases fin with
    | done out => exact out
  have dispatch := src.prefixOf (Step.path path)
  have sel : SlotModel.Selected w e i c :=
    ⟨post,sc,src.selected.system.transfer keep.regs,post.image src.selected.image dispatch.tables,
      keep.root.trans src.selected.root,
      KernelChecked.memory (RequestStep.path dispatch.path) src.selected.ready post keep
        src.selected.memory,by rw [data.debugctl]; exact src.selected.off⟩
  have atSched := q.atSchedule src.origin mt
  have ans : ScheduledAnswer w e (traceWith e sig b) j i (pid (traceWith e sig b) j i) c := by
    refine ⟨sel,data.ordinary src.data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro index hi
    have word := atSched.words index hi
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
    exact word
  have fr : CallFrame i a.cpu.external c.cpu.external :=
    fun p hp => (mt.mem p hp.2).trans (q.frame p hp.1)
  exact ⟨src,path,len,⟨ans,fun p hp => fr.fromInputs src.frame p ⟨hp.2,hp.1⟩,
    (ans.state i).trans src.origin.runnable,dispatch.current⟩,dispatch,
    Step.conditions path src.conditions post sc,keep,data,fr⟩

theorem getpidPhysical (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e) (nr : regRax (traceWith e sig b j).cpu = 31) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 202 k a (fun l c =>
      Scheduled w e sig b j i ip k a 202 (pid (traceWith e sig b) j i) l c ∧
      l = k + 202 + 2 * (deliveries (traceWith e sig b) l - deliveries (traceWith e sig b) k)) := by
  have p := (getpidTimed src he nr).map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ hit => hit.tick b)
  apply p.weaken
  rintro l c ⟨out,count⟩
  have := out.length
  exact ⟨out,by omega⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
