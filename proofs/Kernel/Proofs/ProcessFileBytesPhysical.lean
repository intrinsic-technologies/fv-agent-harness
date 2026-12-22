import Kernel.Proofs.ProcessFileBytesIntervals
import Kernel.Proofs.ProcessFileBytesTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Assembly Assembly.Slice NetRun.DenialVisit
open ProcessView (nr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i j : Nat}

theorem checkedVisits (other : NonWriteRow (fun n => n ∉ [1,3]))
    (scalar : WriteRow 1) (vector : WriteRow 3) (faults : TrapRow)
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b j)
    (user : (traceWith e sig b i).cpu.CPL = 3)
    (adj : Adjacent (traceWith e sig b) i j) :
    Visit (traceWith e sig b) i j := by
  have family := ProcessBoundary.family
  have lt := adj.order
  rcases (family.work.physical.user boot (cov.mono (Nat.le_of_lt lt)) user).hit with
    ⟨p,v,src⟩ | ⟨priv,_,_⟩
  · have step : UserRun.Step w e sig b i (traceWith e sig b i) v :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with gap | ⟨y,o,tr⟩
    · exact (cov i lt gap).elim
    obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have log := tr.userEdge p step.checked src.user.system.device.boundary
    have first := Kept.user (s := traceWith e sig b) (i := i) log.frame
    have one := Preserves.step (s := traceWith e sig b) (i := i) first.tables first.pool
      src.resources.tables.boot.fs
    rcases tr.route with (cpu | trap | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
    · have bound : j ≤ i+1 := Nat.le_of_not_gt fun early =>
        adj.quiet (i+1) (Nat.lt_succ_self _) early cpu.ready.slot.user.cpl
      rw [show j = i+1 by omega]
      apply one.2.visit
      intro t slot desc u pos _ hit
      exact absurd (cpu.ready.slot.user.cpl.symm.trans hit.entry.2.2.1) (by decide)
    · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr trap)
      have tail := faults (family.entry mid src log) trap cov adj
      apply (one.2.trans tail lt).visit
      intro t slot desc u pos _ hit
      obtain ⟨_,_,rip,_⟩ := trap.trap.target
      exact RunGuardCold.idt_ne_lstar _ (rip.symm.trans hit.entry.2.2.2.1)
    · have call := src.user.issuedAt p tr issue
      have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
      have ent := family.entry mid src log
      by_cases writing : nr (traceWith e sig b) i ∈ [1,3]
      · rcases List.mem_cons.mp writing with one | three
        · exact scalar ent call one cov adj
        exact vector ent call (List.mem_singleton.mp three) cov adj
      exact (one.2.trans (other ent call writing cov adj) lt).other writing
    · obtain ⟨_,_,_,atZ,_,obsZ⟩ := irq.trip.actual p.atIndex p.covered
      subst z r
      have bound : j ≤ i+2 := Nat.le_of_not_gt fun early =>
        adj.quiet (i+2) (by omega) early irq.post.slot.user.cpl
      have rest : Throughout (traceWith e sig b) (i+1) j := by
        intro l lo hi
        obtain rfl : l = i+1 := by omega
        exact Kept.user (s := traceWith e sig b) (i := i+1)
          (UserRun.UserEdge.leave (b := b) irq).frame
      apply (one.2.trans (rest.preserves lt one.1).2 lt).visit
      intro t slot desc u pos _ hit
      have miss : (traceWith e sig b (i+1)).cpu.RIP ≠ Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip := by
        rw [irq.trip.delivery.rip]
        decide
      exact miss hit.entry.2.2.2.1
  exact absurd (priv.symm.trans user) (by decide)

theorem framesAtCuts (other : NonWriteRow (fun n => n ∉ [1,3]))
    (scalar : WriteRow 1) (vector : WriteRow 3) (faults : TrapRow) : FramesAtCuts := by
  unfold FramesAtCuts
  dsimp only
  intro w e sig b i j boot cov lt user later quiet
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  rw [sim.state (cov.mono (Nat.le_of_lt lt))] at user
  rw [sim.state cov] at later
  have adj : Adjacent (traceWith e sig b) i j := by
    refine ⟨lt,later,?_⟩
    intro k lo hi
    rw [← sim.state (cov.mono (Nat.le_of_lt hi))]
    exact quiet k lo hi
  exact (checkedVisits other scalar vector faults boot (sim.covered.mp cov) user adj).transfer
    (Nat.le_of_lt lt) fun l le => (sim.state (cov.mono le)).symm

end Kernel.Proofs.Direct.ProcessFileBytes
