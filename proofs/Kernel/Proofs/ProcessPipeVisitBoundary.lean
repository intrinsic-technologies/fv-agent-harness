import Kernel.Proofs.ProcessPipeVisit
import Kernel.Proofs.ProcessPipeCallOnce
import Kernel.Proofs.ProcessRingsUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Spec.Execution (SignalSchedule)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {s : TraceStates} {b : PlatformState} {k j t u : Nat} {v i : Slot} {p : Rings.Pipe}

omit [Kernel.Proofs.NetworkConfig] in
theorem latest (start : (s k).cpu.CPL = 3) (le : k ≤ t) :
    ∃ j, k ≤ j ∧ j ≤ t ∧ (s j).cpu.CPL = 3 ∧
      ∀ r, j < r → r ≤ t → (s r).cpu.CPL ≠ 3 := by
  induction t with
  | zero => exact ⟨k,Nat.le_refl _,le,start,fun r lo hi => by omega⟩
  | succ t ih =>
    by_cases user : (s (t+1)).cpu.CPL = 3
    · exact ⟨t+1,le,Nat.le_refl _,user,fun r lo hi => (Nat.not_lt_of_le hi lo).elim⟩
    have before : k ≤ t := Nat.le_of_lt_succ ((Nat.lt_or_eq_of_le le).resolve_right (fun eq => user (eq ▸ start)))
    obtain ⟨j,lo,hi,seen,gap⟩ := ih before
    refine ⟨j,lo,by omega,seen,?_⟩
    intro r lower upper
    rcases Nat.lt_or_eq_of_le upper with lt | rfl
    · exact gap r lower (Nat.le_of_lt_succ lt)
    exact user

section
open Kernel.Proofs.Checked.Execution

theorem userCount {o : StepObs}
    (hit : UserRun.UserEdge w e sig b v t (s t) (s (t+1)) o) :
    Rings.count s (t+1) p = Rings.count s t p := by
  refine (ProcessRings.quiet_of_frame (s := s) (t := t) (p := p) ?_).cnt
  apply hit.frame.mono
  intro a ha
  apply Or.inl
  change 0x200000 ≤ a.toNat ∧ a.toNat < 0x1200000
  unfold ProcessRings.RowByte at ha
  omega

private theorem checkedVisit (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (t+1))
    (le : j ≤ t) (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ r, j < r → r ≤ t → (traceWith e sig b r).cpu.CPL ≠ 3)
    (changed : Rings.count (traceWith e sig b) (t+1) p ≠ Rings.count (traceWith e sig b) t p) :
    j < t ∧ ∃ v, Transport.active (traceWith e sig b j) v ∧
      ProcessSwitch.KernelVisit w e sig b j v := by
  have pre := cov.mono (Nat.le_succ_of_le le)
  rcases (ProcessBoundary.family.work.physical.user boot pre user).hit with
    ⟨atJ,v,src⟩ | ⟨priv,_,_⟩
  · have step : UserRun.Step w e sig b j (traceWith e sig b j) v :=
      (src.user.cpu.stepCases atJ src.user.system.tables).elim id
        ((src.decodeStack atJ).mpr (familyDecode atJ src))
    rcases step.outcome with miss | ⟨y,o,tr⟩
    · exact (cov j (Nat.lt_succ_of_le le) miss).elim
    obtain ⟨_,atY,obs⟩ := tr.edge.actual atJ.atIndex atJ.covered
    subst y o
    have log := tr.userEdge atJ step.checked src.user.system.device.boundary
    have lt : j < t := by
      rcases Nat.lt_or_eq_of_le le with earlier | rfl
      · exact earlier
      exact (changed (userCount (s := traceWith e sig b) log)).elim
    refine ⟨lt,v,src.user.cpu.ready.slot.active,?_⟩
    rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
    · exact (gap (j+1) (Nat.lt_succ_self _) lt cpu.ready.slot.user.cpl).elim
    · have mid := Assembly.hereNext atJ tr.edge log.run log.control (.trap src.user atJ.atIndex tr fault)
      exact ⟨ProcessBoundary.family.entry mid src log,.inr fault⟩
    · have call := src.user.issuedAt atJ tr issue
      have mid := Assembly.hereNext atJ tr.edge log.run log.control (.syscall src.user atJ.atIndex call)
      exact ⟨ProcessBoundary.family.entry mid src log,.inl ⟨_,_,call⟩⟩
    obtain ⟨_,_,_,atZ,_,obsZ⟩ := irq.trip.actual atJ.atIndex atJ.covered
    subst z r
    have eq : t = j+1 := by
      have late : ¬ j+2 ≤ t := fun hi => gap (j+2) (by omega) hi irq.post.slot.user.cpl
      omega
    subst t
    exact (changed (userCount (s := traceWith e sig b)
      (UserRun.UserEdge.leave (b := b) irq))).elim
  exact absurd (priv.symm.trans user) (by decide)

end

open Kernel.Spec.Execution

theorem commitVisits : CommitVisits := by
  intro w e sig b k t p wr xs boot first cov commit
  obtain ⟨j,lo,hi,user,gap⟩ := latest (s := traceWith e sig b) first.1 commit.1
  have sim := ProcessBoundary.replay (sig := sig) boot
  have atJ := sim.state (cov.mono (Nat.le_succ_of_le hi))
  have change := ProcessPipeCall.commitChanged commit
  unfold Rings.count at change
  rw [sim.state cov,sim.state (cov.mono (Nat.le_succ t))] at change
  have seen := user
  rw [atJ] at seen
  obtain ⟨lt,v,active,entry⟩ := checkedVisit (p := p) boot (sim.covered.mp cov) hi seen
    (fun r a c => by rw [← sim.state (cov.mono (Nat.le_succ_of_le c))]; exact gap r a c) change
  exact ⟨j,v,⟨lo,lt⟩,⟨user,by rw [atJ]; exact active⟩,gap,entry⟩

end Kernel.Proofs.Direct.ProcessPipeVisit
