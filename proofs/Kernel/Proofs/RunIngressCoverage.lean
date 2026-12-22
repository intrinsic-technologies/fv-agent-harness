import Kernel.Proofs.DmaRunGuards
import Kernel.Proofs.RunIngressInputs
import Kernel.Proofs.DmaRunServiceWrites
import Kernel.Proofs.EgressRunRegisters
import Kernel.Proofs.RunSecurityBus
import Kernel.Proofs.ConsoleSafetyStep

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {cfg : Ena.Config} {d : Ena.Device} {m : Ram} {i : Ena.Input}
  {e : PlatformEnv} {x : PlatformState} {t : BusCpu} {s : Option AsyncSignal}

theorem AqLayout.of_regs (regs : NicBar.AdminRegs cfg m) : AqLayout cfg m := by
  refine ⟨regs.aq,?_⟩
  rw [regs.aqCaps]

theorem AqLayout.capture (regs : NicBar.AdminRegs cfg m)
    (safe : ∀ ev ∈ barEvents cfg m, ev.offset ≠ Reg.devCtl) :
    AqLayout cfg (DmaRun.captureStep cfg d m).ram :=
  .of_regs (regs.keep (EgressRun.capture_config d safe))

theorem ServiceInputs.of_targets (writes : DmaRun.ServiceTargets cfg d m i)
    (sq : ∀ ev ∈ barEvents cfg m, ev.offset = Reg.rxSqDb → RxSqLayout d)
    (aq : let a := DmaRun.captureStep cfg d m
          a.nic.ctrl.adminTail.isSome → i.adminReady → AqLayout cfg a.ram)
    (tx : let a := prepareService cfg d m i (barEvents cfg m)
          i.txFetchReady → EgressRun.ReadsTx cfg a.nic a.ram) :
    ServiceInputs cfg d m i :=
  ⟨sq,aq,writes.prepare.rx,tx,writes.asyncRx⟩

def InputsAt (e : PlatformEnv) (x : PlatformState) : Prop :=
  ∀ {t}, BusStep e x t →
    ServiceInputs x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)

theorem InputsAt.of_memory (ret : retiredMemory e x = some m)
    (service : ServiceInputs x.nic.cfg x.nic.dev m (e.nicInput x.stepNum)) :
    InputsAt e x := by
  intro u bus
  rwa [Option.some.inj (bus.ram.symm.trans ret)]

theorem InputsAt.of_bus (bus : BusStep e x t)
    (service : ServiceInputs x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)) :
    InputsAt e x :=
  of_memory bus.ram service

theorem InputsAt.of_raised (bus : BusStep e (raiseSignal s x) t)
    (service : ServiceInputs x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)) :
    InputsAt e (raiseSignal s x) := by
  apply of_bus bus
  rw [(raised_fields s x).1,(raised_fields s x).2.2.1]
  exact service

theorem ServiceInputs.quiet (writes : DmaRun.ServiceTargets cfg d m i)
    (events : barEvents cfg m = [])
    (regs : d.ctrl.adminTail ≠ none → NicBar.AdminRegs cfg m)
    (tx : let a := prepareService cfg d m i (barEvents cfg m)
          i.txFetchReady → EgressRun.ReadsTx cfg a.nic a.ram) :
    ServiceInputs cfg d m i := by
  refine .of_targets writes ?_ ?_ tx
  · simp [events]
  · simp only [DmaRun.captureStep,events,List.foldl_nil]
    intro pending _
    apply AqLayout.of_regs
    apply regs
    change d.ctrl.adminTail.isSome = true at pending
    intro none
    rw [none] at pending
    contradiction

structure ServiceAt (e : PlatformEnv) (x : PlatformState) : Prop where
  targets : ∀ {t}, BusStep e x t →
    DmaRun.ServiceTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)
  inputs : InputsAt e x
  admin : ∀ {t}, BusStep e x t →
    DmaRun.AdminGuard x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)

theorem ServiceAt.guards (service : ServiceAt e x) (bus : BusStep e x t) :
    DmaRun.Guards x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum) :=
  .ofService (service.targets bus) (service.inputs bus) (service.admin bus)

theorem ServiceAt.of_bus (bus : BusStep e x t)
    (writes : DmaRun.ServiceTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum))
    (service : ServiceInputs x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum))
    (admin : DmaRun.AdminGuard x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)) :
    ServiceAt e x := by
  refine ⟨?_,InputsAt.of_bus bus service,?_⟩
  all_goals
    intro u other
    rwa [RunSecurity.bus_unique other bus]

theorem ServiceAt.of_raised (bus : BusStep e (raiseSignal s x) t)
    (writes : DmaRun.ServiceTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum))
    (service : ServiceInputs x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum))
    (admin : DmaRun.AdminGuard x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)) :
    ServiceAt e (raiseSignal s x) := by
  apply of_bus bus
  all_goals
    rw [(raised_fields s x).1,(raised_fields s x).2.2.1]
    assumption

structure BootFrameAt (e : PlatformEnv) (x : PlatformState) : Prop where
  prepare : ∀ {t}, BusStep e x t →
    DmaRun.PrepareTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)
  inputs : InputsAt e x

abbrev BootFrame (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a _ _ => BootFrameAt e (raiseSignal (sig k) a)

theorem BootFrameAt.of_raised (bus : BusStep e (raiseSignal s x) t)
    (prepare : DmaRun.PrepareTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum))
    (service : ServiceInputs x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)) :
    BootFrameAt e (raiseSignal s x) := by
  refine ⟨?_,InputsAt.of_raised bus service⟩
  intro u other
  rw [RunSecurity.bus_unique other bus,(raised_fields s x).1,(raised_fields s x).2.2.1]
  exact prepare

structure BootInputsAt (e : PlatformEnv) (x : PlatformState) : Prop where
  guards : ∀ {t}, BusStep e x t →
    DmaRun.Guards x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)

theorem BootInputsAt.prepare (h : BootInputsAt e x) (bus : BusStep e x t) :
    DmaRun.PrepareTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum) :=
  (h.guards bus).prepare

theorem BootInputsAt.inputs (h : BootInputsAt e x) : InputsAt e x :=
  fun bus => (h.guards bus).inputs

theorem ServiceAt.toBoot (service : ServiceAt e x) : BootInputsAt e x :=
  ⟨fun bus => service.guards bus⟩

theorem BootInputsAt.of_bus (bus : BusStep e x t)
    (guards : DmaRun.Guards x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)) :
    BootInputsAt e x := by
  constructor
  intro u other
  rwa [RunSecurity.bus_unique other bus]

theorem BootInputsAt.of_raised (bus : BusStep e (raiseSignal s x) t)
    (guards : DmaRun.Guards x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)) :
    BootInputsAt e (raiseSignal s x) := by
  apply of_bus bus
  rw [(raised_fields s x).1,(raised_fields s x).2.2.1]
  exact guards

abbrev BootCheck (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a _ _ => BootInputsAt e (raiseSignal (sig k) a)

def BootCoverage (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop :=
  ∀ n < k, BootInputsAt e (steppedWith e sig b n)

variable {sig : SignalSchedule} {b y : PlatformState} {j k : Nat}

theorem BootCoverage.zero : BootCoverage e sig b 0 :=
  fun n lt => (Nat.not_lt_zero n lt).elim

theorem BootCoverage.mono (h : BootCoverage e sig b k) (le : j ≤ k) :
    BootCoverage e sig b j :=
  fun n lt => h n (Nat.lt_of_lt_of_le lt le)

theorem BootCoverage.extend (h : BootCoverage e sig b j)
    (atJ : traceWith e sig b j = x) (cov : CoveredPrefix e sig b j)
    (path : Span e sig (BootCheck e sig) j x k y) : BootCoverage e sig b k := by
  intro n lt
  rcases Nat.lt_or_ge n j with before | after
  · exact h n before
  · exact (path.traced atJ cov).2.2 n after lt

theorem BootCoverage.of_span (path : Span e sig (BootCheck e sig) 0 b k y) :
    BootCoverage e sig b k :=
  zero.extend rfl covered_zero path

theorem pre_or_first (state : TraceStates) (n : Nat) :
    Console.PreUser state n ∨ ∃ d < n, Kernel.Proofs.Checked.FirstUser state d := by
  induction n with
  | zero => exact .inl .zero
  | succ n ih =>
    rcases ih with pre | ⟨d,lt,first⟩
    · by_cases user : (state n).cpu.CPL = 3
      · exact .inr ⟨n,Nat.lt_succ_self _,user,pre⟩
      left
      intro j lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
      · exact pre j h
      · exact user
    · exact .inr ⟨d,Nat.lt_succ_of_lt lt,first⟩

variable [Kernel.Proofs.NetworkConfig]

theorem InputRule.of_cases
    (early : ∀ {w e sig b k}, Booted pin w e b →
      Console.PreUser (traceWith e sig b) (k+1) → InputsAt e (steppedWith e sig b k))
    (later : ∀ {w e sig b d k}, Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d →
      d ≤ k → CoveredPrefix e sig b (k+1) → InputsAt e (steppedWith e sig b k)) :
    InputRule := by
  intro w e sig b k t hb cov bus
  rcases pre_or_first (traceWith e sig b) (k+1) with pre | ⟨d,lt,first⟩
  · exact early hb pre bus
  · exact later hb first (Nat.le_of_lt_succ lt)
      (covered_succ_iff.mpr ⟨cov,RunSecurity.noGap bus⟩) bus

end Kernel.Proofs.Direct.RunIngress
