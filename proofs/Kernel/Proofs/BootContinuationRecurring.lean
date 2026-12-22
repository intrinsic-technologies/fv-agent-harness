import Kernel.Proofs.AssemblySliceEnd
import Kernel.Proofs.BootContinuationUserNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Assembly (Here hereNext)
open Assembly.Slice (LaterUser FreshGetpid)
open SlotModel.SysTransition (IssuedCall)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k n : Nat} {slot : Fin 16} {ip : Addr} {poll : Resume.Post}

def VisitAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (poll : Resume.Post) : Resume.Post := fun k x =>
  (Here w e sig b k x ∧ ∃ i, LaterUser w e sig b k x i) ∨
    (x.cpu.CPL = 0 ∧ x.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip ∧ poll k x)

theorem VisitAt.userOrIdlePost (out : VisitAt w e sig b poll k x) :
    UserOrIdlePost (VisitAt w e sig b poll) k x := by
  refine ⟨?_,out⟩
  rcases out with ⟨_,i,src⟩ | ⟨priv,pc,_⟩
  · have active := src.user.cpu.ready.slot
    exact .inl ⟨active.user.cpl,by rw [active.active] <;> rfl⟩
  · exact .inr ⟨priv,pc⟩

structure VisitCases (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (poll : Resume.Post) : Prop where
  decode : ∀ {k x i}, Here w e sig b k x → LaterUser w e sig b k x i →
    UserRun.Remaining i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i
  syscall : ∀ {k i n ip}, Here w e sig b (k+1) (traceWith e sig b (k+1)) →
    LaterUser w e sig b k (traceWith e sig b k) i →
    UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) →
    IssuedCall w e sig b k i n ip → ¬ FreshGetpid i (traceWith e sig b k) →
    Resume.Plan e sig (Assembly.Tick w e sig b) (k+1) (traceWith e sig b (k+1))
      (VisitAt w e sig b poll)
  fault : ∀ {k x i y o}, Here w e sig b (k+1) y →
    LaterUser w e sig b k x i → traceWith e sig b k = x →
    UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
    UserRun.AtTrap w sig (k+1) i y →
    Resume.Plan e sig (Assembly.Tick w e sig b) (k+1) y (VisitAt w e sig b poll)
  idle : ∀ {k}, CoveredPrefix e sig b k → (traceWith e sig b k).cpu.CPL = 0 →
    (traceWith e sig b k).cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip → poll k (traceWith e sig b k) →
    Resume.Plan e sig (Assembly.Tick w e sig b) k (traceWith e sig b k)
      (fun j y => k < j ∧ VisitAt w e sig b poll j y)

theorem VisitAt.fresh (p : Here w e sig b (k+1) (traceWith e sig b (k+1)))
    (src : LaterUser w e sig b k (traceWith e sig b k) slot)
    (log : UserRun.UserEdge w e sig b slot k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (call : IssuedCall w e sig b k slot n ip)
    (hit : FreshGetpid slot (traceWith e sig b k)) :
    Resume.Plan e sig (Assembly.Tick w e sig b) (k+1) (traceWith e sig b (k+1))
      (VisitAt w e sig b poll) := by
  obtain ⟨nr,_,_,peer⟩ := hit
  obtain ⟨_,_,plan⟩ := src.reenter p log call nr peer
  apply plan.plan.weaken
  rintro l z ⟨_,_,_,_,_,here,next,_⟩
  exact .inl ⟨here,_,next⟩

theorem VisitCases.atUser (h : VisitCases w e sig b poll) (p : Here w e sig b k x)
    (src : LaterUser w e sig b k x slot) :
    NextVisit w e sig (VisitAt w e sig b poll) k x := by
  have step : UserRun.Step w e sig b k x slot :=
    (src.user.cpu.stepCases p src.user.system.tables).elim id (h.decode p src)
  rcases step.outcome with gap | ⟨y,o,tr⟩
  · exact ⟨step.checked.replay,.inl gap⟩
  obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
  subst y o
  have log := tr.userEdge p step.checked src.user.system.device.boundary
  have lift : Resume.Plan e sig (Assembly.Tick w e sig b) (k+1) (traceWith e sig b (k+1))
      (VisitAt w e sig b poll) → NextVisit w e sig (VisitAt w e sig b poll) k x := by
    intro plan
    refine ⟨log.replay,.inr ⟨_,_,tr.edge,?_⟩⟩
    exact (plan.map (Q := ReplayStep w e sig) fun _ _ _ _ _ t => t.replay).weaken
      (fun out => out.userOrIdlePost)
  rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨_,_,irq⟩
  · obtain ⟨dev,reg⟩ := src.user.system.device.transition p.boot tr src.registered
    have user := src.user.nextAt p tr step.checked cpu dev
    have next := hereNext p tr.edge log.run log.control (.user user)
    exact lift (.here (.inl ⟨next,slot,src.through (.snoc (.zero _ _) tr.edge log) user reg⟩))
  · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
    exact lift (h.fault mid src p.atIndex tr log fault)
  · have call := src.user.issuedAt p tr issue
    have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
    apply lift
    obtain rfl := p.atIndex
    by_cases hit : FreshGetpid slot (traceWith e sig b k)
    · exact VisitAt.fresh mid src log call hit
    exact h.syscall mid src log call hit
  · have mid := (src.user.firstNmi p irq).2.2
    obtain ⟨user,reg,_⟩ := irq.resumeRegistered mid src.user p.atIndex src.registered
    exact .userNmi irq (.inl ⟨irq.resumedHere mid user,slot,
      src.through (irq.userSpan mid src.user p.atIndex) user reg⟩)

end Kernel.Proofs.Direct.BootPair
