import Kernel.Proofs.NicExecIngressSelected
import Kernel.Proofs.NicAdminMacBacking
import Kernel.Proofs.NicAdminMacHorizon

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable Assembly Assembly.Slice
open RunGuardCold (FirstStop adminPath)
open SlotModel.SysTransition (IssuedCall PidVisit PidFresh)
open SlotModel.Schedule (successor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y z a : PlatformState} {k j l m n : Nat} {i : Fin 16} {entry sp ip : Addr}
  {o r : StepObs} {up : Bool}

open NicAdmin.Mac (BootEvidence CommandJournal)

theorem bootBeforeOrAdopted (boot : BootEvidence w e sig b) (hb : Booted pin w e b)
    (prior : ∀ t < k, (traceWith e sig b t).cpu.CPL ≠ 3) :
    BeforePosts e sig b k (traceWith e sig b k) ∨
      MacLog.Complete w (MacLog.stores e sig b) k := by
  induction k with
  | zero => exact .inl ⟨.zero _ _⟩
  | succ k ih =>
    have past : ∀ t < k, (traceWith e sig b t).cpu.CPL ≠ 3 :=
      fun t hi => prior t (Nat.lt_succ_of_lt hi)
    have log := boot.checks (n := k) fun t le => prior t (Nat.lt_succ_of_le le)
    rcases ih past with early | done
    · cases eq : (traceWith e sig b (k+1)).nic.dev.rx with
      | none => exact .inl ⟨early.path.snoc log.success (absent log.success eq)⟩
      | some queue =>
        have hist := log.advance hb.1 (boot.history hb past)
        exact .inr (hist.active (.inr (.inr (.inr (.inr (.inr (by rw [eq]; rfl)))))))
    · exact .inr fun i => log.write.keep (done i)

def HistorySilent : Prop :=
  ∀ {w e rx sig b k x y}, Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y →
    PrivateBacked x.cpu.external → (∀ t, t ≤ k → MacLog.At w e sig b t) →
    (Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false) →
    ¬ RunNmi.Cut w e sig b k x → SilentBoot w e sig b k →
    AtTick w e rx sig b k x y

theorem Context.observedBoot (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y)
    (boot : BootEvidence w e sig b) (silent : HistorySilent)
    (path : Span e sig (Assembly.Tick w e sig b) 0 b (k+1) (traceWith e sig b (k+1))) :
    AtTick w e rx sig b k x y := by
  have hb := ctx.left.initial
  have ticks := (path.traced (b₀ := b) rfl covered_zero).2.2
  have prior : ∀ t < k+1, (traceWith e sig b t).cpu.CPL ≠ 3 := by
    intro t hi
    rw [(ticks t (Nat.zero_le _) hi).kernel]
    decide
  rcases bootBeforeOrAdopted boot hb prior with early | done
  · exact ctx.beforeTick early
  have pre : PrivateBacked x.cpu.external := by
    rw [← ctx.left.actual]
    apply boot.privateBacked hb
    rintro t hi ⟨d,le,first,_⟩
    exact prior d (Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt le hi)) first.1
  rcases (ticks k (Nat.zero_le _) (Nat.lt_succ_self _)).uart with quiet | reported
  · by_cases inside : InFilter w e rx sig b k x y
    · exact ctx.inFilterTick inside
    by_cases cut : RunNmi.Cut w e sig b k x
    · exact ctx.cutTick pre cut
    have normal := ctx.pair.extra.control.imp_right (fun right => right.resolve_right inside)
    have hist : ∀ t, t ≤ k → MacLog.At w e sig b t := by
      intro t le
      exact boot.history hb fun d hd => prior d (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hd le))
    exact silent ctx pre hist normal cut ⟨fun t le => prior t (Nat.lt_succ_of_le le),done,path,quiet⟩
  rw [ctx.left.actual] at reported
  exact ctx.reportTick pre reported

theorem Context.observed (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y)
    (boot : BootEvidence w e sig b) (silent : HistorySilent) :
    AtTick w e rx sig b k x y ∨ Remainder w e sig b k := by
  have hb := ctx.left.initial
  rcases bootToGetpid hb sig k with ⟨_,path⟩ | ⟨n,lo,first,_⟩
  · exact .inl (ctx.observedBoot boot silent path)
  apply ctx.fromFirst first lo
  apply boot.privateBacked hb
  rintro t hi ⟨d,le,earlier,_⟩
  exact first.2 d (Nat.lt_of_le_of_lt le hi) earlier.1

def LaterBacking : Prop :=
  ∀ {w e rx sig b k x y}, Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y →
    (Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false) →
    Remainder w e sig b k → PrivateBacked x.cpu.external

end Kernel.Proofs.Direct.RunIngress
