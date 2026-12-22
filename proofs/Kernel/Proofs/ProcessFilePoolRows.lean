import Kernel.Proofs.ProcessFilePoolOpen

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open ProcessFiles (FileKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {v : Fin 16} {obs : StepObs}

theorem userFrame (edge : UserRun.UserEdge w e sig b v i x y obs) :
    Frame FileKeep x.cpu.external y.cpu.external := by
  apply edge.frame.mono
  intro p hp
  have := FileKeep.bounds hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  omega

private theorem checkedVisits (calls : Row (fun _ => True)) (faults : FaultRow)
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b j)
    (part : Interval (traceWith e sig b) i j)
    (start : (traceWith e sig b i).cpu.CPL = 3)
    (keep : ProcessView.Call pin (traceWith e sig b) 1 i →
      ProcessView.nr (traceWith e sig b) i ∉ [5,23,25,28,29]) :
    Keeps (traceWith e sig b) i j := by
  intro fd o u held
  have lt := part.order
  have pre := cov.mono (Nat.le_of_lt lt)
  rcases (ProcessBoundary.family.work.physical.user boot pre start).hit with
    ⟨p,v,src⟩ | ⟨priv,_,_⟩
  · have step : UserRun.Step w e sig b i (traceWith e sig b i) v :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with gap | ⟨y,o,tr⟩
    · exact (cov i lt gap).elim
    obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have log := tr.userEdge p step.checked src.user.system.device.boundary
    have one : Keeps (traceWith e sig b) i (i+1) := by
      apply keepsOfFrames
      intro m lo hi
      obtain rfl : m = i := by omega
      exact userFrame log
    rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
    · have eq : j = i+1 := by
        have no : ¬ i+1 < j := fun h =>
          part.quiet (i+1) (Nat.lt_succ_self i) h cpu.ready.slot.user.cpl
        omega
      subst j
      exact one held
    · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
      exact one.trans (faults (ProcessBoundary.family.entry mid src log) fault cov part) (Nat.le_succ _) held
    · have call := src.user.issuedAt p tr issue
      have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
      refine one.trans (calls (ProcessBoundary.family.entry mid src log) call trivial cov part ?_)
        (Nat.le_succ _) held
      rintro rfl
      exact keep call.start.origin.entered
    obtain ⟨_,_,_,atZ,_,obsZ⟩ := irq.trip.actual p.atIndex p.covered
    subst z r
    have bound : j ≤ i+2 := Nat.le_of_not_lt fun early =>
      part.quiet (i+2) (by omega) early irq.post.slot.user.cpl
    refine one.trans (keepsOfFrames ?_) (Nat.le_succ _) held
    intro m lo hi
    obtain rfl : m = i+1 := by omega
    exact userFrame (UserRun.UserEdge.leave (b := b) irq)
  exact absurd (priv.symm.trans start) (by decide)

theorem visits (calls : Row (fun _ => True)) (faults : FaultRow) : Visits := by
  unfold Visits
  dsimp only
  intro w e sig b i j boot cov part start keep fd o u held
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have lt := part.order
  have eq := sim.state (cov.mono (Nat.le_of_lt lt))
  have checked := part.checked sim cov
  have kept : Keeps (traceWith e sig b) i j :=
    checkedVisits calls faults boot (sim.covered.mp cov) checked (eq ▸ start) (by
      intro call
      unfold ProcessView.Call Transport.entered at call
      rw [← eq,← sim.state (cov.mono lt)] at call
      unfold ProcessView.nr
      rw [← eq]
      exact keep call)
  exact kept.physical sim cov (Nat.le_of_lt lt) held

end Kernel.Proofs.Direct.ProcessFilePool
