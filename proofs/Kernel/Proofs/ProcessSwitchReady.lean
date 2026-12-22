import Kernel.Proofs.ProcessSwitchFiles
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessSwitchClear

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall ScheduledAnswer)
open RunGuardCold (AnswerReady)
open Assembly.Slice (UserResources)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

def NoDoorbell (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (m l : Nat) : Prop :=
  ∀ t, m ≤ t → t < l → (∀ r, m ≤ r → r ≤ t → (traceWith e sig b r).cpu.CPL = 0) →
    Tx.txDoorbellWrites (obsWith e sig b t) = []

def AnswerReturns (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  ∀ {j i ip result q x m l},
    Waiting w e sig b j i ip result 1 q x →
    AnswerReady w e sig b (UserResources w) i result m x →
    j < m → m ≤ l → Kernel.Spec.Execution.CoveredPrefix e sig b l →
    ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l →
    ∃ c, Returned w e sig b j i ip result l c ∧
      Frame (UserState.Reads i) (traceWith e sig b q).cpu.external c.cpu.external ∧
      FetchClear c ∧ NoDoorbell e sig b m l

theorem fileReturned (tail : AnswerReturns w e sig b)
    (call : IssuedCall w e sig b j i n ip)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (receipt : let s := traceWith e sig b
      ∃ t m, ∃ x : PlatformState, t < m ∧ m ≤ l ∧ Applied s j t ∧
        Frame (UserState.Reads i) (s t).cpu.external x.cpu.external ∧
        ScheduledAnswer w e s j i (s t).cpu.GPR[0] x ∧
        AnswerReady w e sig b (UserResources w) i (s t).cpu.GPR[0] m x) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    ∃ t < l, Applied s j t ∧ (s l).cpu.GPR[0] = (s t).cpu.GPR[0] ∧
      ProcessView.Unchanged i (s t) (s l) := by
  obtain ⟨t,m,x,lt,le,app,fr,ans,ready⟩ := receipt
  have wait := Waiting.answerReady (t := t) call.start ans ready fr
  obtain ⟨c,done,keep,_⟩ := tail wait ready (Nat.lt_trans app.order lt) le cov next
  have under := Nat.lt_of_lt_of_le lt le
  exact ⟨t,under,Returned.files (ProcessBoundary.replay ready.boot) app under done keep⟩

end Kernel.Proofs.Direct.ProcessSwitch
