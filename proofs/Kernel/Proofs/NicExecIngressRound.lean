import Kernel.Proofs.NicExecIngressSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable Assembly Assembly.Slice
open RunGuardCold (FirstStop adminPath)
open SlotModel.SysTransition (IssuedCall PidVisit PidFresh)
open SlotModel.Schedule (successor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y z a : PlatformState} {k j l m n : Nat} {i : Fin 16} {entry sp ip : Addr}
  {o r : StepObs} {up : Bool}
open Kernel.Spec.Elf

theorem compareIssue (src : User w e sig b k x i) (registered : RunService.Registration e sig b k x)
    (p : Here w e sig b k x) (clear : x.cpu.Debug_Single_Step_Trap_Detected = false)
    (nr : regRax x.cpu = 31)
    (b0 : userMappedByte x.cpu.external x.cpu.RIP.toNat 0x0f i)
    (b1 : userMappedByte x.cpu.external (x.cpu.RIP+1).toNat 5 i)
    (peer : FreshPeer i x entry sp) :
    Resume.PrefixPlan e sig (Compared w e sig b) k x
      (fun l y => ∃ j, k ≤ j ∧ NextVisit w e sig b i entry sp j l y) := by
  apply (comparedPrefix p src registered).bind
  rintro j y ⟨pauses,ready,u,here,reg⟩
  have path := (pauses.registeredSpan p src registered).2.2.2
  have kept := peer.through src (path.map fun _ _ _ _ _ t => t.1)
  have bytes := userByteAfterPauses src.cpu pauses
  have code0 := (bytes _ _).mpr b0
  have code1 := (bytes _ _).mpr b1
  rw [← pauses.rip] at code0 code1
  have number : regRax y.cpu = 31 := by
    unfold regRax at *
    rw [pauses.gpr]
    exact nr
  obtain ⟨tr,log,call⟩ := u.cpu.mappedSyscall here (ready.canFetch (pauses.single clear))
    ⟨u.cpu.ready.slot.root,u.current,u.runnable⟩ u.system.roles u.system.device.boundary code0 code1
  have here' := hereNext here tr.edge log.run log.control (Stop.syscall u here.atIndex call)
  apply Resume.PrefixPlan.cons tr.edge (Compared.user log u.cpu.ready.slot.user.cpl)
  obtain rfl := here.atIndex
  obtain ⟨_,_,plan⟩ := comparedSwitch u reg here' log call number kept
  exact plan.toPrefix.weaken fun out => ⟨j,(pauseRegs pauses).1,out⟩

theorem compareRound (src : User w e sig b k x i) (registered : RunService.Registration e sig b k x)
    (p : Here w e sig b k x) (clear : x.cpu.Debug_Single_Step_Trap_Detected = false)
    (tf : x.cpu.RFLAGS.extractLsb' 8 1 = 0)
    (code : PidCode i x) (peer : FreshPeer i x entry sp) :
    Resume.PrefixPlan e sig (Compared w e sig b) k x
      (fun l y => ∃ j, k+1 ≤ j ∧ NextVisit w e sig b i entry sp j l y) := by
  apply (comparedPrefix p src registered).bind
  rintro m a ⟨pauses,ready,u,here,reg⟩
  have path := (pauses.registeredSpan p src registered).2.2.2
  have bytes := userByteAfterPauses src.cpu pauses
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := code
  have clean := pauses.single clear
  rw [← pauses.rip] at b0 b1 b2 b3 b4 b5 b6
  obtain ⟨tr,log,cpu,pc,number,dbg,kept⟩ := u.cpu.mappedPid here (ready.canFetch clean)
    u.system.device.boundary ((bytes _ _).mpr b0) ((bytes _ _).mpr b1) ((bytes _ _).mpr b2)
    ((bytes _ _).mpr b3) ((bytes _ _).mpr b4)
  obtain ⟨dev,next⟩ := u.system.device.transition here.boot tr reg
  have user := u.nextAt here tr (log.user u.cpu.ready.slot.user.cpl).1 cpu dev
  have atNext := hereNext here tr.edge log.run log.control (.user user)
  have history := path.map (Q := UserRun.UserEdge w e sig b i) (fun _ _ _ _ _ t => t.1)
  have after := peer.through src (history.snoc tr.edge log)
  apply Resume.PrefixPlan.cons tr.edge (Compared.user log u.cpu.ready.slot.user.cpl)
  have syscall : userMappedByte (traceWith e sig b (m+1)).cpu.external
      (traceWith e sig b (m+1)).cpu.RIP.toNat 0x0f i := by
    rw [pc]
    exact (kept _ _).mpr ((bytes _ _).mpr b5)
  have high : userMappedByte (traceWith e sig b (m+1)).cpu.external
      ((traceWith e sig b (m+1)).cpu.RIP+1).toNat 5 i := by
    have add : a.cpu.RIP+5+1 = a.cpu.RIP+6 := BitVec.add_assoc a.cpu.RIP 5#64 1#64
    rw [pc,add]
    exact (kept _ _).mpr ((bytes _ _).mpr b6)
  apply (compareIssue user next atNext (dbg clean (pauses.tf.trans tf)).1 number
    syscall high after).weaken
  rintro _ _ ⟨j,lo,out⟩
  exact ⟨j,Nat.le_trans (Nat.succ_le_succ (pauseRegs pauses).1) lo,out⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem backingThrough (lo : l ≤ k) (pre : PrivateBacked (traceWith e sig b l).cpu.external)
    (next : ∀ t, l ≤ t → t < k → PrivateBacked (traceWith e sig b t).cpu.external →
      PrivateBacked (traceWith e sig b (t+1)).cpu.external) :
    PrivateBacked (traceWith e sig b k).cpu.external := by
  induction lo with
  | refl => exact pre
  | @step t bound ih =>
    exact next t bound (Nat.lt_succ_self t)
      (ih fun u low hi => next u low (Nat.lt_succ_of_lt hi))

theorem Context.afterVisit (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y)
    (pre : PrivateBacked (traceWith e sig b l).cpu.external) (done : Completed w e e sig b b l)
    (lo : l ≤ k) (code : PidCode 1 (traceWith e sig b l)) :
    AtTick w e rx sig b k x y ∨
      ∃ m ≤ k, Span e sig (Compared w e sig b) l (traceWith e sig b l) m (traceWith e sig b m) ∧
        ∃ j, l+1 ≤ j ∧ NextVisit w e sig b 1 (bump (elfEntry w.elfController)) 0x103feffc0
          j m (traceWith e sig b m) := by
  obtain ⟨here,u,_,_⟩ := done.later
  obtain ⟨clear,tf⟩ := done.freshDebug
  have hb := ctx.left.initial
  have plan := compareRound u.user u.registered here clear tf code
    (done.controller hb (adminPath hb sig))
  obtain ⟨m,_,hi,last,_,span,ticks⟩ := plan.traceBound (b₀ := b) rfl here.covered
    (Nat.le_succ_of_le lo)
  rcases Nat.eq_or_lt_of_le hi with eq | lt
  · subst m
    have check := (ticks k lo (Nat.lt_succ_self _)).2
    have back := backingThrough lo pre fun t low high =>
      let step := ticks t low (Nat.lt_succ_of_lt high)
      step.2.backed step.1
    rw [ctx.left.actual] at check back
    exact .inl (check.compare ctx back)
  exact .inr ⟨m,Nat.le_of_lt_succ lt,span,last.resolve_left (Nat.ne_of_lt lt)⟩

end Kernel.Proofs.Direct.RunIngress
