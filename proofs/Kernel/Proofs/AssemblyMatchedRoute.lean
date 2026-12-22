import Kernel.Proofs.AssemblyMatchedVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.NetRow (SentAt)
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {v : Fin 16}

open DeferredTx (Retained)
open BootPair (VisitAt)
open SlotModel.SysTransition (IssuedCall)

def MatchedLanding (poll H : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (k t : Nat) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (MatchedStep H w e sig b k) n t (traceWith e sig b t)
    (fun l y => VisitAt w e sig b (poll w e sig b) l y ∧ Transfer (traceWith e sig b) k l)

structure MatchedWork (poll H : Invariant) : Prop where
  initial : ∀ {w e sig b d}, Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d →
    H w e sig b d (traceWith e sig b d)
  user : ∀ {w e sig b k v}, Here w e sig b k (traceWith e sig b k) →
    LaterUser w e sig b k (traceWith e sig b k) v →
    UserRun.Transition w e sig b k (traceWith e sig b k) v (traceWith e sig b (k+1)) (obsWith e sig b k) →
    UserRun.UserEdge w e sig b v k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))
  iret : ∀ {w e sig b k v}, Here w e sig b k (traceWith e sig b k) →
    LaterUser w e sig b k (traceWith e sig b k) v →
    RunNmi.UserRoundTrip v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (traceWith e sig b (k+2))
      (obsWith e sig b k) (obsWith e sig b (k+1)) →
    H w e sig b (k+1) (traceWith e sig b (k+1)) → H w e sig b (k+2) (traceWith e sig b (k+2))
  fault : ∀ {w e sig b k v}, PhysicalEntry H w e sig b k v →
    UserRun.AtTrap w sig (k+1) v (traceWith e sig b (k+1)) →
    MatchedLanding poll H w e sig b k (k+1)
  call : ∀ {w e sig b k v n ip}, PhysicalEntry H w e sig b k v →
    IssuedCall w e sig b k v n ip → MatchedLanding poll H w e sig b k (k+1)
  idle : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b (k+1) →
    (traceWith e sig b k).cpu.CPL = 0 → (traceWith e sig b k).cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip →
    poll w e sig b k (traceWith e sig b k) → Ledger w e sig b k → ClockCut e sig b k (traceWith e sig b k) →
    PidCut (traceWith e sig b) k → Retained w (traceWith e sig b) (obsWith e sig b) k →
    ((∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3) → H w e sig b k (traceWith e sig b k)) →
    MatchedLanding poll H w e sig b k k

theorem MatchedWork.physical {poll H : Invariant} (h : MatchedWork poll H) : MatchedCases poll H := by
  refine ⟨h.initial,?_⟩
  intro w e sig b k hb cov hit bal clock pid held prev
  rcases hit with ⟨p,v,src⟩ | ⟨priv,pc,cur⟩
  · have step : UserRun.Step w e sig b k (traceWith e sig b k) v :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with gap | ⟨y,o,tr⟩
    · exact (cov k (Nat.lt_succ_self _) gap).elim
    obtain ⟨cov1,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have log := tr.userEdge p step.checked src.user.system.device.boundary
    have adv := h.user p src tr log
    have check := PhysicalStep.user p src.user tr.edge log bal clock held adv
    have one := RunGuardCold.Cost.PausedTo.retire (gate := fun _ _ => False)
      (cur := fun _ _ => True) .here (fun f => f) tr.edge check.matched tr.carries
    have cpl := src.user.cpu.ready.slot.user.cpl
    have seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3 := ⟨k,Nat.le_refl _,cpl⟩
    have current : Carry H w e sig b k (traceWith e sig b k) := ⟨held,prev seen⟩
    have entry : Here w e sig b (k+1) (traceWith e sig b (k+1)) →
        PhysicalEntry H w e sig b k v := fun mid =>
      ⟨p,src,tr,log,mid,bal,check.1.ledger bal,(clock (.inl cpl) seen).user log,
        check.1.pid (pid seen),current,check.2 current⟩
    have join : MatchedLanding poll H w e sig b k (k+1) → MatchedLanding poll H w e sig b k k := by
      rintro ⟨n,_,plan⟩
      refine ⟨1+n,by omega,one.bind (m := n) ?_⟩
      rintro _ _ ⟨rfl,rfl⟩
      exact plan
    rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
    · obtain ⟨dev,reg⟩ := src.user.system.device.transition p.boot tr src.registered
      have user := src.user.nextAt p tr step.checked cpu dev
      have next := hereNext p tr.edge log.run log.control (.user user)
      refine ⟨1,by decide,one.weaken ?_⟩
      rintro _ _ ⟨rfl,rfl⟩
      exact ⟨.inl ⟨next,v,src.through (.snoc (.zero _ _) tr.edge log) user reg⟩,
        userTransfer src.user tr.edge log cpu.ready.slot.user.cpl⟩
    · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
      exact join (h.fault (entry mid) fault)
    · have call := src.user.issuedAt p tr issue
      have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
      exact join (h.call (entry mid) call)
    · obtain ⟨_,atZ,obs2⟩ := irq.trip.leave.actual (b₀ := b) rfl cov1
      subst z r
      exact ⟨2,by decide,(physicalNmi p src irq tr bal clock held (prev seen) adv (h.iret p src irq)).map
        fun _ _ _ _ _ st => st.matched⟩
  exact h.idle hb cov priv pc cur bal clock pid held prev

end Kernel.Proofs.Direct.NetRun.DenialVisit
