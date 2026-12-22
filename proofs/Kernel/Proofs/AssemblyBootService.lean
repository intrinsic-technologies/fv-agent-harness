import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.EgressRunStartup
import Kernel.Proofs.RunServiceSafeAdmin
import Kernel.Proofs.RunServiceTargets
import Kernel.Proofs.RunServiceSpan

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open RunIngress (BootCheck ServiceInputs)
open EgressRun (BeforeTx QuietTx)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {h i k j : Nat} {o : StepObs} {t : BusCpu}
  {live : List RxCompletion} {cfg : Ena.Config} {d : Ena.Device} {m : Ram}

theorem bootInputs (input : Ena.Input) (idle : EgressRun.Unposted d)
    (writes : DmaRun.ServiceTargets cfg d m input)
    (control : Programmed cfg (handled cfg d m).nic (handled cfg d m).ram)
    (sq : ∀ ev ∈ barEvents cfg m, ev.offset = Reg.rxSqDb → RunIngress.RxSqLayout d)
    (skip : ∀ ev ∈ barEvents cfg m, ev.offset ≠ Reg.txSqDb) :
    ServiceInputs cfg d m input := by
  have pre := (idle.prepare input skip).1
  exact .of_targets writes sq (fun _ _ => .of_regs control.admin)
    fun _ => .idle pre.1 pre.2.1

theorem Active.bootStep (a : Active e sig b h live k x) (tx : BeforeTx e sig b k x)
    (edge : Edge e sig k x y o) (safe : Preserves e sig k x y o)
    (quiet : QuietTx k x y o) : BootCheck e sig k x y o := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  have targets := a.targets edge bus safe
  have events := safe.eventsAt edge bus
  obtain ⟨_,run⟩ := a
  have control := run.capture edge bus safe
  apply RunIngress.BootInputsAt.of_raised bus
  refine DmaRun.Guards.ofService targets ?_ (fun _ => control.safeAdmin)
  refine bootInputs _ tx.idle targets control
    (fun ev hit loc => ((events ev hit).2 loc).elim) ?_
  intro ev hit loc
  have seen : ev ∈ Tx.txDoorbellWrites (complete e (raiseSignal (sig k) x) t).2 := by
    apply List.mem_filter.mpr
    refine ⟨?_,beq_iff_eq.mpr loc⟩
    change ev ∈ barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram
    rw [(raised_fields _ _).1]
    exact hit
  unfold QuietTx at quiet
  rw [quiet] at seen
  contradiction

variable [Kernel.Proofs.NetworkConfig]

theorem Active.bootSpan (a : Active e sig b h live i x) (hb : Booted pin w e b)
    (tx : BeforeTx e sig b i x) (path : Span e sig (Preserves e sig) i x j y)
    (quiet : Span e sig QuietTx i x j y) :
    Span e sig (BootCheck e sig) i x j y := by
  have events := (quiet.traced tx.state tx.cover).2.2
  have advance : ∀ {l z}, Span e sig (Preserves e sig) i x l z → l ≤ j →
      Active e sig b h live l z ∧ BeforeTx e sig b l z ∧
        Span e sig (BootCheck e sig) i x l z := by
    intro l z steps
    induction steps with
    | zero => exact fun _ => ⟨a,tx,.zero _ _⟩
    | @snoc k p q obs earlier edge safe ih =>
      intro le
      have lo := earlier.fold (fun n _ => i ≤ n) (Nat.le_refl i)
        (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
      obtain ⟨active,pre,span⟩ := ih (by omega)
      have silent := events k lo le
      obtain ⟨_,atNext,atObs⟩ := edge.actual pre.state pre.cover
      rw [pre.state,atNext,atObs] at silent
      exact ⟨(active.edge edge safe).1,(pre.edge hb edge silent).2,
        span.snoc edge (active.bootStep pre edge safe silent)⟩
  exact (advance path (Nat.le_refl j)).2.2

theorem Active.bootQuiet (a : Active e sig b h live i x) (hb : Booted pin w e b)
    (tx : BeforeTx e sig b i x) (path : Span e sig (NicExec.Quiet w e sig) i x j y) :
    Span e sig (BootCheck e sig) i x j y := by
  have span := path.fold (fun k z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      Span e sig (Preserves e sig) i x k z) ⟨a.scheduled.dma,.zero _ _⟩
    fun _ _ _ _ pre step q => ⟨by rw [step.timing.2.2.1,pre.1],pre.2.snoc step (.quiet q pre.1)⟩
  apply a.bootSpan hb tx span.2
  exact path.map fun _ _ _ _ _ q => by
    unfold QuietTx Tx.txDoorbellWrites
    rw [q.tracked.quiet.2.2]
    rfl

end Kernel.Proofs.Direct.RunService
