import Kernel.Proofs.SysCallFcntlDone
import Kernel.Proofs.ColdGuardSlotFcntlHistory
import Kernel.Proofs.SysCallFcntlQuietPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records ChannelPath Channels Owners)
open Kernel.Proofs.Direct.ProcessRun (RoleStep Roles)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AnswerAt AnswerWords GuardBytes AtDispatchEntry)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

abbrev HP := SysTransition.History.Protected

omit [Kernel.Proofs.NetworkConfig] in
theorem liftH {n : Nat} {x : View} {Q : View → Prop}
    (h : SysTransition.History.Safe.Proof n x Q) : Kernel.Proofs.Registry.PC.Avoid.Cert HP n x Q :=
  sites (fun _ _ s => ⟨⟨s.original,s.mxcsr⟩,s.skip⟩) h

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {P : Addr → Prop}
  {i : Fin 16} {u x y z v : View} {ret : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem fcntlHistoryHandler (call : SysTransition.Caller i ret x)
    (h : SysTransition.Selected 0x2083e2 x y) (nr : SysTransition.number x = 29) :
    Kernel.Proofs.Registry.PC.Avoid.Cert HP 2 y (SysTransition.Handler x 29 ret) := by
  refine AvoidCert.weaken (liftH (SysTransition.History.Safe.tail2083e2 h.pc
    (h.toArgs.toHeld.stack call))) ?_
  rintro z ⟨dest,regs,mem,_⟩
  have same : KeepsRegs [0,1,2,6,8,9] x.regs z.regs := regs ▸ h.toArgs.restored
  have sp := same 4 (by decide) (by decide)
  have stable (j : Nat) (hj : j < 32) (h45 : j ∉ [4,5]) : z.regs[j] = y.regs[j] := by
    rw [regs]
    exact SysTransition.popped_keep y j hj h45
  refine ⟨dest,?_,same,mem.trans h.mem,?_⟩
  · intro low
    refine ⟨same 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.first,
      (stable 2 (by decide) (by decide)).trans h.second,
      (stable 1 (by decide) (by decide)).trans h.third,?_,sp,rfl⟩
    intro bad
    change SysTransition.number x = 19 at bad
    rw [nr] at bad
    exact absurd bad (by decide)
  · rw [sp,mem,h.mem,call.returnWord]

theorem toHandler {s : TraceStates} {j : Nat} {ip : Addr}
    (o : Origin s j i ip u) (nr : u.regs[0] = 29) :
    Kernel.Proofs.Registry.PC.Avoid.Cert HP (162+21) u
      (fun x => ∃ y, Fresh i u y ∧ SysTransition.Handler y 29 0x200cae x) := by
  refine AvoidCert.bind (k := 21) (liftH (SysTransition.History.LoaderBoundary.protectedOrigin o)) ?_
  intro y fresh
  have number : SysTransition.number y = 29 := by rw [fresh.arguments.1,nr]
  have route : SysTransition.History.Safe.Route 0x2082af 0x2083e2 (SysTransition.number y) 10 :=
    number.symm ▸ SysTransition.History.Safe.routeFcntl
  refine AvoidCert.bind (k := 2) (liftH (SysTransition.History.Safe.select fresh.toCaller
    (by rw [number]; decide) route)) ?_
  intro z h
  exact AvoidCert.weaken (fcntlHistoryHandler fresh.toCaller h number) fun x hx => ⟨y,fresh,hx⟩

theorem advanceH {s : TraceStates} {k : Nat} {o : StepObs} {owner : Owners}
    (h : Kernel.Proofs.Registry.PC.Avoid.Step HP w e sig k (s k) (s (k+1)) o)
    (seen : ∃ j ≤ k, (s j).cpu.CPL = 3) (roles : Roles s k) (channels : Channels s k owner) :
    Roles s (k+1) ∧ Channels s (k+1) owner := by
  have fr : Kernel.Proofs.Registry.ChannelFrame s k :=
    .of_frames (h.1.frame.mono fun _ hp => .inr hp) (h.1.frame.mono fun _ hp => .inl (.inl (.inr hp)))
  exact ⟨roles.advance (RoleStep.frame (h.1.frame.mono fun _ hp => .inl (.inl (.inr hp))))
      (fun _ eq => (h.2 eq).elim),
    channels.frame_after seen (fun _ => h.2) fr.same fr.live (fun v _ => fr.original v)⟩

theorem channelsH {b a c : PlatformState} {k l : Nat} {owner : Owners}
    (path : Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step HP w e sig) k a l c)
    (state : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3)
    (roles : Roles (traceWith e sig b) k) (channels : Channels (traceWith e sig b) k owner) :
    Roles (traceWith e sig b) l ∧ Channels (traceWith e sig b) l owner := by
  have steps := (path.traced state cov).2.2
  have le := path.fold (fun j _ => k ≤ j) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
  clear path
  induction le with
  | refl => exact ⟨roles,channels⟩
  | @step j hj ih =>
    obtain ⟨r,ch⟩ := ih (fun t lo hi => steps t lo (by omega))
    obtain ⟨v,lt,user⟩ := seen
    exact advanceH (steps j hj (Nat.lt_succ_self _)) ⟨v,Nat.le_trans lt hj,user⟩ r ch

theorem observed {k : Nat} {a c : PlatformState} {o : StepObs}
    (s : Kernel.Proofs.Registry.PC.Avoid.Step History.ProtectedByte w e sig k a c o) :
    History.Observed w e sig k a c o :=
  ⟨s.1.kernel,History.channel s.1.frame s.2,.frame (s.1.frame.mono fun _ => .inl)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem replyAt (sched : Scheduled z i 0x200cae v) (fresh : Fresh i u y)
    (h : SysTransition.Handler y 29 0x200cae x) (mt : Matches x z) :
    SysTransition.Reply i v ∧ memLoad v.ram 0x123ff48 64 = 0x2070b2 := by
  refine ⟨⟨sched.pc,?_,?_,?_⟩,?_⟩
  · rw [sched.sp,mt.regs,h.keep 4 (by decide) (by decide),fresh.spAt]; rfl
  · rw [sched.regs 3 (by decide) (by decide),mt.regs]
    exact (h.keep 3 (by decide) (by decide)).trans fresh.bx
  · rw [sched.regs 15 (by decide) (by decide),mt.regs]
    exact (h.keep 15 (by decide) (by decide)).trans fresh.stride
  · have same : memLoad z.ram 0x123ff48 64 = memLoad x.ram 0x123ff48 64 :=
      mt.mem.load (by direct_bounds)
    rw [sched.top,same,h.mem,SysTransition.pushed]
    refine (read_past _ _ _ _ _ ?_).trans fresh.ret.read
    rw [fresh.spAt]; decide

theorem readyAt {s : TraceStates} {j : Nat} {ip : Addr} (o : Origin s j i ip u) (fresh : Fresh i u y)
    (h : SysTransition.Handler y 29 0x200cae x) (mt : Matches x z)
    (sched : Scheduled z i 0x200cae v) : memLoad v.ram (SysTransition.stateCell i) 32 = 1 := by
  have st := SysTransition.state_nat i
  have hy := FsRecovery.SysClose.fresh_ready o fresh
  have hx : memLoad x.ram (SysTransition.stateCell i) 32 = 1 :=
    ((Sys.handler_frame fresh h).load ⟨by omega,by omega,fun _ _ _ => by unfold Records; omega⟩).trans hy
  have hz : memLoad z.ram (SysTransition.stateCell i) 32 = 1 :=
    (mt.mem.load ⟨by omega,by omega,fun _ _ _ => Records.input (by unfold Records; omega)⟩).trans hx
  exact ((Sys.Updates.low sched.toUpdates).load
    ⟨by omega,by omega,fun _ _ _ => .inr ⟨i,by unfold Window; omega⟩⟩).trans hz

omit [Kernel.Proofs.NetworkConfig] in
theorem wordsAt (fresh : Fresh i u y) (h : SysTransition.Handler y 29 0x200cae x)
    (mt : Matches x z) (sched : Scheduled z i 0x200cae v) :
    AnswerWords i u v.regs[0] (memStore v.ram (SysTransition.raxCell i) v.regs[0]) := by
  apply SysTransition.answer_write
  intro k hk
  have fr : Frame (Window (procTF i).toNat 176) y.ram v.ram := by
    apply Frame.trans (m' := x.ram)
    · apply (Sys.handler_frame fresh h).mono
      intro q hq
      unfold Window at hq
      rw [procTF_nat] at hq
      unfold Records
      omega
    apply Frame.trans (m' := z.ram)
    · apply mt.mem.mono
      intro q hq
      unfold Window at hq
      rw [procTF_nat] at hq
      exact Records.input (by unfold Records; omega)
    · apply (Sys.Updates.low sched.toUpdates).mono
      intro q hq
      unfold Window at hq
      rw [procTF_nat] at hq
      exact .inr ⟨i,by unfold Window; omega⟩
  apply (fresh.words k hk).frame fr
  intro j hj
  have := procTF_nat i
  have ck : (Kernel.Proofs.Direct.Schedule.cell (procTF i) k).toNat = (procTF i).toNat + 8*k := addr_sum _ _ (by omega)
  unfold Window
  rw [addr_sum _ _ (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem guardsAt (fresh : Fresh i u y) (h : SysTransition.Handler y 29 0x200cae x)
    (mt : Matches x z) (sched : Scheduled z i 0x200cae v) :
    Frame GuardBytes u.ram (memStore v.ram (SysTransition.raxCell i) v.regs[0]) := by
  have ra := SysTransition.rax_nat i
  refine Frame.afterWrite _ _ _ (fresh.guards.trans ?_) (by omega) ?_
  · apply Frame.trans (m' := x.ram)
    · apply (Sys.handler_frame fresh h).mono
      rintro q (cur | ⟨j,field⟩)
      · unfold Records; unfold Window at cur; omega
      · unfold Records; unfold Window at field; have := j.isLt; omega
    apply Frame.trans (m' := z.ram)
    · exact mt.mem.mono fun _ hp => hp.input
    · apply (Sys.Updates.low sched.toUpdates).mono
      rintro q (cur | ⟨j,field⟩)
      · exact .inl cur
      · unfold Window at field
        exact .inr ⟨j,by unfold Window; omega⟩
  · rintro q (cur | ⟨j,field⟩) lo hi
    · unfold Window at cur; omega
    · unfold Window at field; omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
