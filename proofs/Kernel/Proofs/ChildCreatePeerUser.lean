import Kernel.Proofs.ChildCreatePreserve
import Kernel.Proofs.ProcessSwitchVisit
import Kernel.Proofs.UserRunPublic
import Kernel.Proofs.FsRunAssembly

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option backward.isDefEq.lazyWhnfCore true
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.Schedule (stateWord)

private theorem userTables {a z : PlatformState} {q : Fin 16}
    (same : AgreeOn Registry.tables a.cpu.external z.cpu.external)
    (run : stateWord a.cpu.external 1 = 1) (old : Exclusive a q) :
    stateWord z.cpu.external 1 = 1 ∧ Exclusive z q := by
  have frame := Registry.file_frame (Registry.fd_fields (same.of_subset Registry.fd_support))
  have roles : Frame ProcessRun.RoleBytes a.cpu.external z.cpu.external :=
    Registry.roles_of_tables same
  exact ⟨(roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run,
    (PreservedTables.files frame).2 q old⟩

theorem Exclusive.peerUser [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {q : Fin 16} {d j : Nat}
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (start : (traceWith e sig b d).cpu.CPL = 3)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (away : ¬ ProcessView.User (traceWith e sig b) d 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    (stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q) ∨
    ∃ p, p ≠ 1 ∧ (ProcessView.Call pin (traceWith e sig b) p d ∨ ProcessBoundary.Fault w e sig b d p) := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  have pre := cov.mono (Nat.le_of_lt lt)
  have atD := sim.state pre
  have initial := start
  rw [atD] at initial run old
  rcases (ProcessBoundary.family.work.physical.user hb (sim.covered.mp pre) initial).hit with
    ⟨p,i,src⟩ | ⟨priv,_,_⟩
  · have other : i ≠ 1 := by
      intro eq
      subst i
      exact away ⟨start,by rw [atD]; exact src.user.cpu.ready.slot.active⟩
    have step : UserRun.Step w e sig b d (Checked.Execution.traceWith e sig b d) i :=
      (src.user.cpu.stepCases p src.user.system.tables).elim id
        ((src.decodeStack p).mpr (familyDecode p src))
    rcases step.outcome with missing | ⟨y,o,tr⟩
    · exact (sim.covered.mp cov d lt missing).elim
    obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
    subst y o
    have log := tr.userEdge p step.checked src.user.system.device.boundary
    have land {t : Nat} (lo : d < t) (hi : t ≤ j)
        (mode : (Checked.Execution.traceWith e sig b t).cpu.CPL = 3)
        (same : AgreeOn Registry.tables (Checked.Execution.traceWith e sig b d).cpu.external
          (Checked.Execution.traceWith e sig b t).cpu.external) :
        stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
      have eq : t = j := (Nat.eq_or_lt_of_le hi).resolve_right fun early =>
        gap t lo early (by rw [sim.state (cov.mono hi)]; exact mode)
      subst t
      rw [sim.state cov]
      exact userTables same run old
    rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
    · apply Or.inl
      apply land (Nat.lt_succ_self _) lt cpu.ready.slot.user.cpl
      obtain ⟨t,ret,eq⟩ := tr.retirement
      rw [show Checked.Execution.traceWith e sig b (d+1) =
        (complete e (raiseSignal (sig d) (Checked.Execution.traceWith e sig b d)) t).1 from
        congrArg Prod.fst eq]
      exact Registry.user_tables (UserRun.at_prefix p) ret.step ret.writes
    · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
      exact .inr ⟨i,other,.inr ⟨ProcessBoundary.family.entry mid src log,fault⟩⟩
    · have call := src.user.issuedAt p tr issue
      refine .inr ⟨i,other,.inl ?_⟩
      unfold ProcessView.Call Transport.entered
      rw [atD,sim.state (cov.mono lt)]
      exact call.start.origin.entered
    obtain ⟨_,_,_,atZ,_,obsZ⟩ := irq.trip.actual p.atIndex p.covered
    subst z r
    have bound : d+2 ≤ j := by
      rcases Nat.eq_or_lt_of_le (show d+1 ≤ j from lt) with eq | more
      · rw [← eq,sim.state (cov.mono lt)] at user
        exact absurd (irq.landing.1.symm.trans user) (by decide)
      exact more
    exact .inl (land (by omega) bound (irq.atUser src.user.cpu).ready.slot.user.cpl
      (Registry.nmi_tables hb.1 irq.trip))
  exact absurd (priv.symm.trans initial) (by decide)

end Kernel.Proofs.Direct.ChildCreate
