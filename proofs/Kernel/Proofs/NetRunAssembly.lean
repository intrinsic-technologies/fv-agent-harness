import Kernel.Proofs.AssemblyRun
import Kernel.Proofs.NetRunEvents
import Kernel.Proofs.NetRunBudget
import Kernel.Proofs.BootContinuationLaunch
import Kernel.Proofs.UserRunScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d c : PlatformState} {j k : Nat} {s : Fin 16} {o r : StepObs}

theorem Uncharged.service (h : Uncharged e sig b k a)
    (p : Assembly.Here w e sig b k a)
    (launch : Registry.Launch (traceWith e sig b) j)
    (u : Assembly.User w e sig b k a 0) (attempt : UserRun.Attempt w e sig k a 0) :
    Obligation w e sig b k := by
  have atK := p.atIndex
  subst a
  obtain ⟨_,ch⟩ := u.system.channels
  have svc := u.system.roles.active_service u.cpu.ready.slot.active u.runnable u.current
  exact service_tick p.boot launch h.before h.budget (UserRun.bar_prefix p) attempt
    u.cpu.ready.slot.user.cpl svc.1 u.runnable u.cpu.ready.slot.confined u.system.roles ch

theorem Uncharged.other (h : Uncharged e sig b k a)
    (p : Assembly.Here w e sig b k a)
    (launch : Registry.Launch (traceWith e sig b) j)
    (u : Assembly.User w e sig b k a s) (ne : s ≠ 0) (attempt : UserRun.Attempt w e sig k a s)
    (denied : Transport.denial FsRun.lm pin (traceWith e sig b) k (CoveredPrefix e sig b)) :
    Obligation w e sig b k := by
  have atK := p.atIndex
  subst a
  have hb := p.boot
  have user := u.cpu.ready.slot.user.cpl
  have bounds := budget_initial (c := traceWith e sig b k) hb h.budget
  obtain ⟨_,ch⟩ := u.system.channels
  refine ⟨fun first => launch.first.unique first ▸ launch.topology,bounds.1,bounds.2,
    idle_emissions h.before.emissions,?_,?_,?_,?_⟩
  · intro kernel
    rw [user] at kernel
    contradiction
  · intro _
    refine ⟨⟨s,u.cpu.ready.slot.active,u.runnable,u.cpu.ready.slot.confined,u.current⟩,?_,
      ch.topology,u.system.roles.identities⟩
    exact fun active => (ne (Option.some.inj (u.cpu.ready.slot.active.symm.trans active))).elim
  · intro _
    right; right; right
    refine ⟨attempt.service_gap ne,?_⟩
    intro cover
    obtain ⟨t,ret⟩ := attempt.resolve_left fun gap => cover k (Nat.lt_succ_self _) gap.1
    exact ret.protected_step (UserRun.at_prefix p) ne
  intro cover
  obtain ⟨t,ret⟩ := attempt.resolve_left fun gap => cover k (Nat.lt_succ_self _) gap.1
  have edge : Edge e sig k (traceWith e sig b k) _ _ := ret.step.retire
  obtain ⟨_,atNext,obs⟩ := edge.actual h.before.state h.before.cover
  have still : CpuNicQuiet (obsWith e sig b k) ∧ (obsWith e sig b k).uartWrites = [] := by
    rw [obs]
    exact ⟨⟨ret.ports.1,ret.ports.2,UserRun.mmio_empty hb.1 (UserRun.bar_prefix p) ret.writes⟩,
      congrArg List.reverse ret.uart⟩
  have counts := UserRun.counters (c := traceWith e sig b k)
    (d := (complete e (raiseSignal (sig k) (traceWith e sig b k)) t).1)
    (ret.full_frame (UserRun.at_prefix p))
  have mmio := still.1.2.2
  rw [obs] at mmio
  refine ⟨?_,?_,h.before.authority hb edge (silent mmio) _,?_,denied,?_,fun _ =>
    ⟨UserRun.StoreBound.ioStores (w := w) hb.1 ret.stores _ _,?_⟩⟩
  · rw [atNext]; exact Nat.le_of_eq counts.1.symm
  · rw [atNext]; exact Nat.le_of_eq counts.2.symm
  · intro _ hit
    unfold Tx.txDoorbellWrites at hit
    rw [still.1.2.2] at hit
    contradiction
  · intro _
    rw [atNext]
    exact ⟨counts.1,counts.2,still⟩
  · intro _ hit
    rw [still.1.2.2] at hit
    contradiction

theorem Uncharged.userCases (h : Uncharged e sig b k a)
    (p : Assembly.Here w e sig b k a)
    (launch : Registry.Launch (traceWith e sig b) j)
    (u : Assembly.User w e sig b k a s) (attempt : UserRun.Attempt w e sig k a s) :
    Obligation w e sig b k ∨
      (s ≠ 0 ∧ Transport.entered pin (traceWith e sig b) k s ∧
        ((regRax a.cpu = 34 ∨ regRax a.cpu = 35) ∨ regRax a.cpu = 36)) := by
  by_cases slot : s = 0
  · subst s
    exact .inl (h.service p launch u attempt)
  by_cases raw : Transport.entered pin (traceWith e sig b) k s ∧
      ((regRax a.cpu = 34 ∨ regRax a.cpu = 35) ∨ regRax a.cpu = 36)
  · exact .inr ⟨slot,raw⟩
  left
  apply h.other p launch u slot attempt
  intro i enter _ nr
  have active : Transport.active (traceWith e sig b k) s := by
    rw [p.atIndex]
    exact u.cpu.ready.slot.active
  have same : s = i := Option.some.inj (active.symm.trans enter.2.1)
  subst i
  rw [p.atIndex] at nr
  exact (raw ⟨enter,nr⟩).elim

theorem Uncharged.delivered (h : Uncharged e sig b k a)
    (p : Assembly.Here w e sig b k a)
    (launch : Registry.Launch (traceWith e sig b) j)
    (u : Assembly.User w e sig b k a s)
    (trip : RunNmi.UserRoundTrip s w e sig k a d c o r) :
    Obligation w e sig b k ∧ Assembly.Stop w e sig b (k+1) d ∧
      Uncharged e sig b (k+1) d ∧ Obligation w e sig b (k+1) ∧
      Uncharged e sig b (k+2) c ∧ UserRun.AtUser w sig (k+2) s c := by
  have landed := h.nmiEnter p.boot trip
  obtain ⟨tick,post⟩ := landed.nmi_tick p.boot trip
  refine ⟨?_,.userNmi u p.atIndex trip,landed,tick,post,trip.atUser u.cpu⟩
  rcases h.userCases p launch u (.inr ⟨_,trip.retired⟩) with ok | ⟨_,enter,_⟩
  · exact ok
  have pc := enter.2.2.2.1
  rw [(trip.trip.enter.actual p.atIndex p.covered).2.1,trip.trip.delivery.rip] at pc
  exact False.elim ((by decide : KernelLinkMap.pinned.nmiIretqPc ≠ Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip) pc)

end Kernel.Proofs.Direct.NetRun
