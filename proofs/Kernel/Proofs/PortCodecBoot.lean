import Kernel.Proofs.PortCodecControl
import Kernel.Proofs.RamfsScheduled
import Kernel.Proofs.ColdGuardPagingNicBacking
import Kernel.Proofs.PrefixPlan
import Kernel.Proofs.ColdGuardPagingNicFiles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {model b c : PlatformState} {o : StepObs}

theorem Nmi.Tracked.control (h : Nmi.Tracked w e sig k b c o) : RunControl b := by
  have mask : interruptFlag (raiseSignal (sig k) b).cpu = 0 := by
    cases h.replay with
    | issue proof => exact proof.boundary.masked
    | enter cpu _ _ => exact cpu.masked
    | leave paused => exact paused.masked
  refine ⟨fun _ => h.cold.text,?_⟩
  cases eq : sig k with
  | none => rw [eq] at mask; exact mask
  | some s => rw [eq] at mask; cases s <;> exact mask

theorem BootPair.ResetOrReportStep.run (h : BootPair.ResetOrReportStep w e sig k b c o) :
    RunEdge w e sig k b c o := by
  rcases h with (read | admin) | shutdown
  · exact read.run
  · exact admin.run
  · exact shutdown.run

theorem BootPair.ResetOrReportStep.control (h : BootPair.ResetOrReportStep w e sig k b c o) :
    RunControl b := by
  rcases h with (read | admin) | shutdown
  · exact read.control
  · exact admin.control
  · exact shutdown.control

theorem BootPair.ResetOrReportStep.beforeConsole
    (h : BootPair.ResetOrReportStep w e sig k b c o) (edge : Edge e sig k b c o) :
    NicExec.BeforeConsole k b c o := by
  rcases h with (read | admin) | shutdown
  · exact read.beforeConsole edge
  · exact admin.beforeConsole edge
  · exact shutdown.beforeConsole edge

namespace PortCodec
open BootPair

def Early (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Paired w e sig fun k a d obs =>
    RunEdge w e sig k a d obs ∧ RunControl a ∧ obs.uartWrites = []

def AtReset (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (k : Nat) (c : PlatformState) : Prop :=
  (∃ j l a i b, Ramfs.Returned w e sig model j l a ∧ RunGuardCold.Response w e sig model l a i b ∧
    ResetOrReport w e sig model l a i b k c) ∧
    Ramfs.Ready w c.cpu.external ∧ BootFiles w c.cpu.external ∧ FlowCert.DmaBacked c.cpu.external

theorem AtReset.control (h : AtReset w e sig model k c) : RunControl c := by
  obtain ⟨_,_,_,_,_,_,_,post⟩ := h.1
  obtain ⟨_,_,_,pre⟩ := post.report
  refine ⟨?_,pre.serial.pos.ready.cpu.masked⟩
  intro _
  rcases post.exit with ⟨_,ip⟩ | ⟨_,_,_,_,_,report⟩
  · rw [ip]
    unfold inText
    decide
  · rw [report.pc]
    unfold inText
    decide

theorem beforeEarly {P : Resume.Post} (plan : Resume.Plan e sig (Early w e sig) 0 model P)
    (control : P (k+1) (traceWith e sig model (k+1)) → RunControl (traceWith e sig model (k+1)))
    (pending : ∀ j ≤ k, ¬ P j (traceWith e sig model j)) :
    let a := traceWith e sig model k
    let d := traceWith e sig model (k+1)
    let obs := obsWith e sig model k
    Edge e sig k a d obs ∧ Early w e sig k a d obs ∧ RunControl d ∧
      ((∀ j ≤ k+1, ¬ P j (traceWith e sig model j)) ∨
        P (k+1) d) := by
  have step (n : Nat) (early : ∀ j ≤ n, ¬ P j (traceWith e sig model j)) :=
    (plan.toPrefix.traceThrough (b₀ := model) rfl covered_zero
      (Nat.zero_le (n+1)) (fun j _ lt _ => early j (Nat.le_of_lt_succ lt))).2.2 n
      (Nat.zero_le n) (Nat.lt_succ_self n)
  have now := step k pending
  refine ⟨now.1,now.2,?_⟩
  by_cases done : P (k+1) (traceWith e sig model (k+1))
  · exact ⟨control done,.inr done⟩
  · have rest : ∀ j ≤ k+1, ¬ P j (traceWith e sig model j) := by
      intro j le
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact pending j (Nat.le_of_lt_succ lt)
      · exact done
    exact ⟨(step (k+1) rest).2.1.2.1,.inl rest⟩

end PortCodec

end Kernel.Proofs.Direct
