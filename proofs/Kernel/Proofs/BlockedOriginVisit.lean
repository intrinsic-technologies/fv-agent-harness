import Kernel.Proofs.BlockedOriginUser
import Kernel.Proofs.BlockedOriginUserSpec
import Kernel.Proofs.ProcessSwitchVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
open Assembly.Slice NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j d : Nat} {park : Prop}

def VisitHistory (park : Prop) : Prop :=
  ∀ {w e sig b j v d},
    KernelVisit w e sig b j v → Sleepers w e sig b j (traceWith e sig b j) →
    j < d → BlockFrame.Interior (traceWith e sig b) j d → Observation w e sig b d →
    ((traceWith e sig b d).cpu.CPL = 3 ∨ park) → Sleepers w e sig b d (traceWith e sig b d)

theorem freshCarries : FreshCarries := by
  intro w e sig b v j l y step old
  exact step.sleepers old

omit [Kernel.Proofs.NetworkConfig] in
theorem previousUser (s : TraceStates) (past : ∃ j < d, (s j).cpu.CPL = 3) :
    ∃ j < d, (s j).cpu.CPL = 3 ∧ BlockFrame.Interior s j d := by
  induction d with
  | zero => obtain ⟨_,lt,_⟩ := past; omega
  | succ d ih =>
    by_cases atD : (s d).cpu.CPL = 3
    · exact ⟨d,Nat.lt_succ_self _,atD,fun _ _ _ => by omega⟩
    obtain ⟨j,lt,user⟩ := past
    have before : j < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt)
      (fun eq => atD (eq ▸ user))
    obtain ⟨k,kd,start,gap⟩ := ih ⟨j,before,user⟩
    refine ⟨k,by omega,start,?_⟩
    intro r kr rd
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ rd) with lt | rfl
    · exact gap r kr lt
    exact atD

theorem intervalFromUser {R : Prop} (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b d) (user : (traceWith e sig b j).cpu.CPL = 3)
    (lt : j < d) (inside : BlockFrame.Interior (traceWith e sig b) j d)
    (edge : ∀ {v}, Assembly.User w e sig b j (traceWith e sig b j) v →
      Span e sig (UserRun.UserEdge w e sig b v) j (traceWith e sig b j)
        d (traceWith e sig b d) → R)
    (finish : ∀ {v}, KernelVisit w e sig b j v → R) : R := by
  have pre := cov.mono (Nat.le_of_lt lt)
  rcases (ProcessBoundary.family.work.physical.user boot pre user).hit with
    ⟨p,v,src⟩ | ⟨priv,_,_⟩
  · have step : UserRun.Step w e sig b j (traceWith e sig b j) v :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with gap | ⟨y,o,tr⟩
    · exact (cov j lt gap).elim
    obtain ⟨_,atY,atO⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have log := tr.userEdge p step.checked src.user.system.device.boundary
    rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
    · have eq : j+1 = d := Nat.le_antisymm lt (Nat.le_of_not_lt
        (fun more => inside _ (Nat.lt_succ_self j) more cpu.ready.slot.user.cpl))
      subst d
      exact edge src.user (.snoc (.zero _ _) tr.edge log)
    · have mid := Assembly.hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
      exact finish ⟨ProcessBoundary.family.entry mid src log,.inr fault⟩
    · have call := src.user.issuedAt p tr issue
      have mid := Assembly.hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
      exact finish ⟨ProcessBoundary.family.entry mid src log,.inl ⟨_,_,call⟩⟩
    rcases Nat.eq_or_lt_of_le (show j+1 ≤ d from lt) with eq | more
    · subst d
      exact edge src.user (.snoc (.zero _ _) tr.edge log)
    obtain ⟨_,_,_,atZ,_,obsZ⟩ := irq.trip.actual p.atIndex p.covered
    subst z r
    have eq : j+2 = d := Nat.le_antisymm more (Nat.le_of_not_lt
      (fun later => inside _ (by omega) later (irq.atUser src.user.cpu).ready.slot.user.cpl))
    have leave := UserRun.UserEdge.leave (b := b) irq
    subst d
    exact edge src.user
      (.snoc (.snoc (.zero _ _) tr.edge log) irq.trip.leave leave)
  exact absurd (priv.symm.trans user) (by decide)

theorem VisitHistory.fromUser (visits : VisitHistory park) (boot : Booted pin w e b)
    (old : Sleepers w e sig b j (traceWith e sig b j)) (user : (traceWith e sig b j).cpu.CPL = 3)
    (lt : j < d) (inside : BlockFrame.Interior (traceWith e sig b) j d)
    (obs : Observation w e sig b d) (goal : (traceWith e sig b d).cpu.CPL = 3 ∨ park) :
    Sleepers w e sig b d (traceWith e sig b d) := by
  refine intervalFromUser boot obs.1 user lt inside ?_ ?_
  · exact fun src path => old.user boot (obs.1.mono (Nat.le_of_lt lt)) src path
  exact fun path => visits path old lt inside obs goal

theorem VisitHistory.users (visits : VisitHistory park) : UserHistory := by
  intro w e sig b d boot cov user
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases past : ∃ j < d, (traceWith e sig b j).cpu.CPL = 3
    · obtain ⟨j,lt,start,inside⟩ := previousUser _ past
      have old := ih j lt (cov.mono (Nat.le_of_lt lt)) start
      intro i blocked
      exact visits.fromUser boot old start lt inside ⟨cov,⟨i,blocked⟩,.inl user⟩ (.inl user)
        i blocked
    exact Sleepers.first boot ⟨user,fun j lt hit => past ⟨j,lt,hit⟩⟩

end Kernel.Proofs.Direct.PipeRetry
