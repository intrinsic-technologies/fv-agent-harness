import Kernel.Proofs.RunGuardAdminPath
import Kernel.Proofs.KeyHandoffSliceVisit
import Kernel.Proofs.AssemblySliceController
import Kernel.Proofs.AssemblySliceCases
import Kernel.Proofs.PrepJoinPair

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Elf Kernel.Spec.GrubBoot
open BootPair (Through)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {source e : PlatformEnv} {s : GrubBoot.State}
  {start b : PlatformState} {sig : SignalSchedule} {l : Nat}

def ScheduledReturn (w : InitialWorld) (e source : PlatformEnv) (sig : SignalSchedule)
    (b start : PlatformState) (l : Nat) : Prop :=
  let y := traceWith e sig b l
  let hw := traceWith source sig start
  Completed w e source sig b start l ∧ KeyHandoff.Visit w e sig b l ∧
    (∃ i ≤ l, Kernel.Proofs.Checked.FirstUser hw i ∧ Program (hw i) ∧ InstalledAt w e sig b i) ∧
    Here w e sig b l y ∧ LaterUser w e sig b l y 1 ∧
    Later w e sig b l y ∧ FxState.ValidSlot y.cpu.external 0 ∧
    (PidCode 1 y → Resume.PrefixPlan e sig (LoopStep w e sig b 1) l y
      (LoopReturn w e sig b 1 (bump (elfEntry w.elfController)) 0x103feffc0))

def HardwareCut (w : InitialWorld) (s : GrubBoot.State) (source e : PlatformEnv)
    (sig : SignalSchedule) (start b : PlatformState) (n : Nat) : Prop :=
  let hw := traceWith source sig start
  ∃ l ≤ n+1, Prefix w e sig b l ∧ Through w s source e start b sig l ∧
    (l = n+1 ∨ (Kernel.Proofs.Checked.FirstUser hw l ∧ InstalledAt w e sig b l ∧ ¬ Program (hw l)) ∨
      ScheduledReturn w e source sig b start l)

structure OnHardware (w : InitialWorld) (s : GrubBoot.State) (source e : PlatformEnv)
    (sig : SignalSchedule) (start b : PlatformState) : Prop where
  observe : ∀ n, Observation w e sig b n
  paired : ∀ n, HardwareCut w s source e sig start b n
  installed : ∀ i, Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i → InstalledAt w e sig b i
  timed : ∀ {cut}, Resume.Ceases sig cut →
    let hw := traceWith source sig start
    let tr := traceWith e sig b
    ∃ i, InstalledAt w e sig b i ∧ Through w s source e start b sig i ∧
      Kernel.Proofs.Checked.FirstUser tr i ∧ Kernel.Proofs.Checked.FirstUser hw i ∧ Resume.SlotZero i (hw i) ∧
      (Program (hw i) ↔ Program (tr i)) ∧
      (Program (hw i) → ∃ l, i+444 ≤ l ∧
        l + 2 * Resume.budget sig cut l (tr l) ≤ i + 444 + 2 * Resume.budget sig cut i (tr i) ∧
        Through w s source e start b sig l ∧ Prefix w e sig b l ∧
        ScheduledReturn w e source sig b start l)

theorem OnHardware.getpid (h : OnHardware w s source e sig start b) {i : Nat}
    (first : Kernel.Proofs.Checked.FirstUser (traceWith source sig start) i)
    (code : Program (traceWith source sig start i)) (n : Nat) :
    (Prefix w e sig b (n+1) ∧ Through w s source e start b sig (n+1)) ∨
    ∃ k ≤ n, Prefix w e sig b k ∧ Through w s source e start b sig k ∧
      ScheduledReturn w e source sig b start k := by
  obtain ⟨k,bound,pre,pair,last⟩ := h.paired n
  rcases Nat.lt_or_eq_of_le bound with lt | rfl
  · rcases last with eq | ⟨other,_,miss⟩ | done
    · exact (Nat.ne_of_lt lt eq).elim
    · obtain rfl := first.unique other
      exact (miss code).elim
    · exact .inr ⟨k,Nat.le_of_lt_succ lt,pre,pair,done⟩
  · exact .inl ⟨pre,pair⟩

open RunGuardCold (adminPath)

theorem bootToGetpid (hb : Booted pin w e b) (sig : SignalSchedule) (n : Nat) :
    Observation w e sig b n :=
  invariant hb (adminStartup hb (adminPath hb sig)).toPrefix n

theorem RemainingCases.release (rest : RemainingCases) :
    InductiveRun Assembly.ExecutionInvariant ∧ Kernel.Proofs.Checked.selectedStartupPageConfinement :=
  rest.runAndKey adminPath

end Kernel.Proofs.Direct.Assembly.Slice
