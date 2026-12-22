import Kernel.Proofs.ProcessFileRegularState
import Kernel.Proofs.ProcessBoundary

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Assembly Assembly.Slice NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.lazyWhnfCore true

variable {P : Ram → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j l : Nat} {s : TraceStates}

theorem NextUser.earliest (next : NextUser s j l) {t : Nat}
    (lt : j < t) (usr : (s t).cpu.CPL = 3) : l ≤ t :=
  Nat.le_of_not_gt fun early => next.away t lt early usr

private theorem prior (s : TraceStates) (l : Nat) :
    (∀ j < l, (s j).cpu.CPL ≠ 3) ∨
    ∃ j < l, (s j).cpu.CPL = 3 ∧ ∀ k, j < k → k < l → (s k).cpu.CPL ≠ 3 := by
  induction l with
  | zero => exact .inl fun _ lt => False.elim (by omega)
  | succ l ih =>
    by_cases user : (s l).cpu.CPL = 3
    · exact .inr ⟨l,Nat.lt_succ_self _,user,fun _ lo hi => False.elim (by omega)⟩
    rcases ih with first | ⟨j,lt,start,away⟩
    · left
      intro k hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | before
      · exact user
      exact first _ before
    refine .inr ⟨j,by omega,start,?_⟩
    intro k lo hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | before
    · exact user
    exact away _ lo before

variable [Kernel.Proofs.NetworkConfig]

theorem visit (frame : Framed P) (calls : CallRow P (fun _ => True)) (faults : TrapRow P)
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (next : NextUser (traceWith e sig b) j l)
    (old : P (traceWith e sig b j).cpu.external) :
    P (traceWith e sig b l).cpu.external := by
  have family := ProcessBoundary.family
  have lt := next.order
  rcases (family.work.physical.user boot (cov.mono (Nat.le_of_lt lt)) user).hit with
    ⟨p,i,src⟩ | ⟨priv,_,_⟩
  · have step : UserRun.Step w e sig b j (traceWith e sig b j) i :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with gap | ⟨y,o,tr⟩
    · exact (cov j lt gap).elim
    obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have log := tr.userEdge p step.checked src.user.system.device.boundary
    have first : Frame FsRun.Records (traceWith e sig b j).cpu.external
        (traceWith e sig b (j+1)).cpu.external := by
      apply log.frame.mono
      intro a ha
      left
      change 0x200000 ≤ a.toNat ∧ a.toNat < 0x1200000
      unfold FsRun.Records at ha
      omega
    rcases tr.route with (cpu | trap | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
    · have bound := next.earliest (Nat.lt_succ_self _) cpu.ready.slot.user.cpl
      rw [show l = j+1 by omega]
      exact frame first old
    · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr trap)
      exact faults (family.entry mid src log) trap cov next old
    · have call := src.user.issuedAt p tr issue
      have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
      exact calls (family.entry mid src log) call trivial cov next old
    · obtain ⟨_,_,_,back,_⟩ := irq.trip.actual p.atIndex p.covered
      have returned : (traceWith e sig b (j+2)).cpu.CPL = 3 := by
        rw [back]
        exact irq.post.slot.user.cpl
      have bound := next.earliest (by omega : j < j+2) returned
      rcases (show l = j+1 ∨ l = j+2 by omega) with eq | eq
      · rw [eq]
        exact frame first old
      rw [eq,back]
      exact frame (irq.frameInputs.mono fun _ hp => FsRun.Records.input hp) old
  · exact absurd (priv.symm.trans user) (by decide)

theorem atUser (start : AtStart P) (frame : Framed P)
    (calls : CallRow P (fun _ => True)) (faults : TrapRow P) : AtUser P := by
  intro w e sig b l boot
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro cov user
    rcases prior (traceWith e sig b) l with first | ⟨j,lt,prev,away⟩
    · exact start boot ⟨user,first⟩
    exact visit frame calls faults boot cov prev ⟨lt,user,away⟩
      (ih _ lt (cov.mono (Nat.le_of_lt lt)) prev)

end Kernel.Proofs.Direct.ProcessFiles.Regular
