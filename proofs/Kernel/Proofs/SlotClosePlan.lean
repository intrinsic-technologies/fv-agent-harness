import Kernel.Proofs.ProcessRingsReleaseCalls
import Kernel.Proofs.SlotCloseRoute
import Kernel.Proofs.AssemblyVisitSeek

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep
  AtSchedule raxCell stateCell)
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y u : View} {i : Fin 16} {U : Fin 4 → Prop} {w : InitialWorld}

theorem handlerLeaf (fresh : Fresh i u y) (handler : SysTransition.Handler y 5 0x200cae x)
    (rt : RuntimeTables w y.ram) (ready : memLoad y.ram (stateCell i) 32 = 1)
    (keep : ∀ q, U q → UsedAt (closedRam x i) q) :
    ProcessRings.Release.OtherCode (Close.Reap.ReleaseP U) (cost x i 0x123ff18 + 14) x
      (fun z => AtSchedule z ∧ RuntimeTables w z.ram ∧
        ∃ v, Exit x i 0x123ff18 0x200cae poolWords v ∧
          z.ram = memStore v.ram (raxCell i) (result x i)) := by
  have sp := (handler.keep 4 (by decide) (by decide)).trans fresh.spAt
  have arg := (handler.keep 7 (by decide) (by decide)).trans fresh.proc
  have bx := (handler.keep 3 (by decide) (by decide)).trans fresh.bx
  have stride := (handler.keep 15 (by decide) (by decide)).trans fresh.stride
  have ret := handler.word
  rw [sp] at ret
  have ram : x.ram = memStore y.ram 0x123ff10 y.regs[5] := by
    rw [handler.mem,SysTransition.pushed,fresh.spAt]; rfl
  have fr : Frame Direct.FsRun.Records y.ram x.ram := by
    rw [ram]
    intro p hp
    apply (Linked.store_frame y.ram 0x123ff10 y.regs[5] (by decide)).outside
    simp only [outside_cons,outside_nil,BitVec.reduceToNat]
    unfold Direct.FsRun.Records at hp
    omega
  have cur : memLoad x.ram (stateCell i) 32 = 1 := by
    have := SysTransition.state_nat i
    exact (fr.load ⟨by omega,by omega,fun _ _ _ => by unfold Direct.FsRun.Records; omega⟩).trans ready
  have marker : memLoad x.ram 0x123ff48 64 = 0x2070b2 := by
    rw [ram]
    exact (read_past _ _ _ _ _ (by decide)).trans fresh.ret.read
  have tables := rt.frame fr
  have pc : x.pc = 0x202ac0 := handler.pc
  apply (Reap.Live.sysCloseAvoid (U := U) (runtime_valid tables)
    (Nat.le_of_lt Direct.FsRun.pool_size.2.2) room fresh.low pc sp arg ret keep).bind
  intro v h
  apply (ProcessRings.Release.Code.fixed
    (framedRelease (U := fun _ => True) (SlotModel.ProcessKill.Framed.Safe.Reply.nonblocking
      (h.reply bx stride) (h.marker marker) (h.ready cur) h.nonblocking))
    (fun _ hp => Close.Reap.ReleaseAll.of hp) Close.Reap.Live.allRows).weaken
  rintro z ⟨atSched,mem⟩
  refine ⟨atSched,?_,v,h,by rw [mem,h.ax]⟩
  rw [mem]
  exact returned_tables (h.runtime room tables) i _

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Replay
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh AtSchedule raxCell
  IssuedCall PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

variable [Kernel.Proofs.NetworkConfig]

theorem closeTyped (call : IssuedCall w e sig b j i n ip)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = 5) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (OrdinaryCall w e sig) cost (j+1)
      (traceWith e sig b (j+1))
      (fun l d => ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        Span e sig (RunGuardCold.Altered.Step w e sig) k a l d ∧ j+1+1 ≤ l ∧
        CloseRun w e sig b j i ip k a l d) := by
  have he := call.env
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  have plan1 : Resume.PlanCost e sig (OrdinaryCall w e sig) (c0+183) (j+1)
      (traceWith e sig b (j+1)) (fun l c => ∃ k a,
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        j+1+c0 ≤ k ∧ AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (SysTransition.History.Step w e sig) k a l c ∧ k+183 ≤ l ∧
        SlotModel.Selected w e i c ∧ Kept a c ∧ DataKept a c ∧
        ∃ x, (∃ y, Fresh i (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x) ∧
          Matches x (view c)) := by
    refine (first.history.map (Q := OrdinaryCall w e sig)
      fun _ _ _ _ _ hit => .inl (Or.inl hit)).bind ?_
    rintro k a ⟨pre0,lo0,ent⟩
    have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
    apply ((SysTransition.Driver.Framed.follow (k := k) (sig := sig) he ent.selected
      (Framed.routedClose ent.origin nr) (.refl _)).history.map (Q := OrdinaryCall w e sig)
      fun _ _ _ _ _ t => .inl (.inr t)).weaken
    rintro l c ⟨hist,lo,sel,kp,dk,x,run,mt⟩
    exact ⟨k,a,pre,lo0,ent,SysTransition.Driver.Framed.Step.path hist,lo,sel,kp,dk,x,run,mt⟩
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable plan1
    (S := fun l d => ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        Span e sig (RunGuardCold.Altered.Step w e sig) k a l d ∧ j+1+1 ≤ l ∧
        CloseRun w e sig b j i ip k a l d) (by
    rintro l c ⟨k,a,pre,lo0,ent,hist,lo,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
    have hd5 : SysTransition.Handler y 5 0x200cae x := by rw [nr] at hd; exact hd
    have rt : RuntimeTables w a.cpu.external :=
      src.resources.tables.frame (ent.frame.mono fun _ hp => Records.input hp)
    have cert := handlerLeaf (U := UsedAt (closedRam x i)) fresh hd5
      (handler_tables fresh hd5 rt sel.ready mt) (fresh_ready ent.origin fresh) fun _ h => h
    have plan := ProcessRings.Release.follow (i := l) (sig := sig)
      (Widen.input fun _ hp => FsRecovery.Close.ReleaseP.input hp) (kernelHandler he)
      sel.ready sel.kernel cert mt
    refine ⟨_,(plan.history.map (Q := OrdinaryCall w e sig)
      fun _ _ _ _ _ t => .inr ⟨ReleaseP (UsedAt (closedRam x i)),t⟩).weaken ?_⟩
    rintro l' d ⟨wide,_,rd,kd,kp2,dk2,_,z,⟨sched,tz,v,ex,ram⟩,mz⟩
    have avoid := wide.map (Q := Kernel.Proofs.Registry.PC.Avoid.Step
      (ReleaseP (UsedAt (closedRam x i))) w e sig) fun _ _ _ _ _ s => Leaf.original s.1
    have run : CloseRun w e sig b j i ip k a l' d :=
      ⟨ent,l,c,x,y,hist,avoid,fresh,hd5,mt,sel,kp,dk,rd,kd,kp2,dk2,z,v,sched,tz,ex,ram,mz⟩
    have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a l' d :=
      (hist.map fun _ _ _ _ _ t => RunGuardCold.Altered.Step.ofHistory t).trans
        (avoid.map fun _ _ _ _ _ t => RunGuardCold.Altered.Step.ofAvoid t fun _ hp => .inl hp)
    have le := FaultDispatch.RolesCut.span_le avoid
    exact ⟨k,a,pre,body,by omega,run⟩)
  exact ⟨c0+183+m,by omega,total⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Replay
