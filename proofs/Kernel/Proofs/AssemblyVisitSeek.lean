import Kernel.Proofs.AssemblyVisitRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Leaf.original {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {k : Nat} {o : StepObs} {P : Addr → Prop}
    (s : Leaf P w e sig k a c o) : Kernel.Proofs.Registry.PC.Avoid.Step P w e sig k a c o :=
  ⟨s.1.1.mono fun _ h => .inl h,s.1.2⟩

theorem transferHeld {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b d : PlatformState} {i : Fin 16} {j l : Nat}
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36)
    (atL : traceWith e sig b l = d) (priv : d.cpu.CPL = 0)
    (roles : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external)
    (held : ∀ v, v ≠ i → Frame (SlotModel.Schedule.HeldBytes v)
      (traceWith e sig b j).cpu.external d.cpu.external) :
    Transfer (traceWith e sig b) j l := by
  rintro v (refused | ⟨wait,other⟩) _
  · exact (refused.2.2.elim (fun h => h.elim away.1 away.2.1) away.2.2).elim
  have ne : v ≠ i := by
    intro eq
    subst v
    exact other ⟨src.user.cpu.ready.slot.user.cpl,src.user.cpu.ready.slot.active⟩
  rw [atL]
  refine ⟨fun active => ?_,fun _ => ⟨(SlotModel.Kill.role_words roles v).1.trans wait.1,
    wait.2.held (held v ne)⟩⟩
  have bad := active.1
  rw [priv] at bad
  contradiction

end Kernel.Proofs.Direct.NetRun.DenialVisit

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Replay
open Kernel.Proofs.Direct.NetRun.DenialVisit
open SysTransition.Driver.Framed (Prefix)
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh AtSchedule raxCell
  IssuedCall PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {ip : Addr} {j k l n t : Nat} {o : StepObs}
  {u x y : View}

theorem seekTyped (call : IssuedCall w e sig b j i n ip)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = 6) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (OrdinaryCall w e sig) cost (j+1)
      (traceWith e sig b (j+1))
      (fun l d => ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        Span e sig (RunGuardCold.Altered.Step w e sig) k a l d ∧ j+1+1 ≤ l ∧
        SeekRun w e sig b j i ip k a l d) := by
  have he := call.env
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  have plan1 : Resume.PlanCost e sig (OrdinaryCall w e sig) (c0+185) (j+1)
      (traceWith e sig b (j+1)) (fun l c => ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        j+1+c0 ≤ k ∧ AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (SysTransition.History.Step w e sig) k a l c ∧ k+185 ≤ l ∧
        SlotModel.Selected w e i c ∧ Kept a c ∧ DataKept a c ∧
        ∃ x, (∃ y, Fresh i (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x) ∧
          Matches x (view c)) := by
    refine (first.history.map (Q := OrdinaryCall w e sig)
      fun _ _ _ _ _ hit => .inl (Or.inl hit)).bind ?_
    rintro k a ⟨pre0,lo0,ent⟩
    have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
    apply ((SysTransition.Driver.Framed.follow (k := k) (sig := sig) he ent.selected
      (routedLseek ent.origin nr) (.refl _)).history.map (Q := OrdinaryCall w e sig)
      fun _ _ _ _ _ t => .inl (.inr t)).weaken
    rintro l c ⟨hist,lo,sel,kp,dk,x,run,mt⟩
    exact ⟨k,a,pre,lo0,ent,SysTransition.Driver.Framed.Step.path hist,lo,sel,kp,dk,x,run,mt⟩
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable plan1
    (S := fun l d => ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        Span e sig (RunGuardCold.Altered.Step w e sig) k a l d ∧ j+1+1 ≤ l ∧
        SeekRun w e sig b j i ip k a l d) (by
    rintro l c ⟨k,a,pre,lo0,ent,hist,lo,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
    have hd6 : SysTransition.Handler y 6 0x200cae x := by rw [nr] at hd; exact hd
    have rt : RuntimeTables w a.cpu.external :=
      src.resources.tables.frame (ent.frame.mono fun _ hp => Records.input hp)
    have rx := seek_tables fresh hd6 rt sel.ready mt
    have start : Entry i (view a) x := enter ent.origin nr fresh hd6
    have cert := handlerAvoid start rx.files rx.balanced
    have plan := Kernel.Proofs.Registry.PC.Avoid.followOther (i := l) (sig := sig)
      (Widen.input fun _ hp => FsRecovery.Close.ReleaseP.input hp) (kernelHandler he)
      sel.ready sel.kernel cert mt
    refine ⟨_,(plan.history.map (Q := OrdinaryCall w e sig)
      fun _ _ _ _ _ t => .inr (Kernel.Proofs.Direct.NetRun.DenialVisit.RowLeaf.fixed (P := ReleaseAll) t)).weaken ?_⟩
    rintro l' d ⟨wide,_,rd,kd,kp2,dk2,_,v,⟨z,ret,sched,ram⟩,mv⟩
    have avoid := wide.map (Q := Kernel.Proofs.Registry.PC.Avoid.Step ReleaseAll w e sig)
      fun _ _ _ _ _ s => Leaf.original s
    have done := (ret.stored start sched ram).transfer mv
    have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a l' d :=
      (hist.map fun _ _ _ _ _ t => RunGuardCold.Altered.Step.ofHistory t).trans
        (avoid.map fun _ _ _ _ _ t => RunGuardCold.Altered.Step.ofAvoid t fun _ hp => .inl hp)
    have le := FaultDispatch.RolesCut.span_le avoid
    exact ⟨k,a,pre,body,by omega,ent,l,c,x,hist,avoid,start,mt,rx,sel,kp,dk,rd,kd,kp2,dk2,done⟩)
  exact ⟨c0+185+m,by omega,total⟩

end Kernel.Proofs.Direct.SlotModel.SysSeek.Replay
