import Kernel.Proofs.ProcessForkResult
import Kernel.Proofs.ProcessForkShrink
import Kernel.Proofs.ProcessRunForkBirth
import Kernel.Proofs.AssemblySliceFaultPeer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (lm field)
open SlotModel.SysTransition (AnswerWords)
open SlotModel.FaultDispatch (SurvivorBytes)
open SlotModel.ProcessRun (ForkBirth)
open NetRun.DenialVisit (AtCut VisitInvariant Transfer QueueCut Shrinking)
open Assembly.Slice (UserResources)
open RunGuardCold (AnswerReady ParkLocal)
open ProcessView (pid)
open ProcessView.Files (Applied)
set_option autoImplicit false

def ForkPeers (p : Fin 16) (a x : PlatformState) : Prop :=
  ∀ i, i ≠ p → Transport.live lm a i →
    Frame (SurvivorBytes i) a.cpu.external x.cpu.external ∧
    Frame (UserState.Reads i) a.cpu.external x.cpu.external ∧ field x i 696 = field a i 696

def ForkChild (s : TraceStates) (j t m : Nat) (p : Fin 16) (ip : Addr) (x : PlatformState) : Prop :=
  ∃ c : Fin 16, 3 ≤ c.val ∧ pid s t c = pid s m c ∧ (pid s t c).toNat = (s t).cpu.GPR[0].toNat ∧
    ForkBirth (s j) ip p c x ∧ pid s j p = pid s m p

def ForkPublication (s : TraceStates) (j t : Nat) : Prop :=
  ∀ (q : Fin 16) d, j ≤ d → (∀ u, j < u → u ≤ d+1 → (s u).cpu.CPL = 0) →
    field (s d) q lm.procStateOff = 0 → Transport.live lm (s (d+1)) q →
    d < t ∧ 0 < (s t).cpu.GPR[0].toInt ∧ (pid s t q).toNat = (s t).cpu.GPR[0].toNat

def ForkReceipt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (p : Fin 16) (ip : Addr) (j l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ t m, ∃ x : PlatformState, t < m ∧ m ≤ l ∧ Applied s j t ∧
    Frame (UserState.Reads p) (s t).cpu.external x.cpu.external ∧
    AnswerWords p (view (s (j+1))) (s t).cpu.GPR[0] x.cpu.external ∧
    AnswerReady w e sig b (UserResources w) p (s t).cpu.GPR[0] m x ∧
    ForkPeers p (s j) x ∧ (0 < (s t).cpu.GPR[0].toInt → ForkChild s j t m p ip x) ∧
    ForkPublication s j t

structure ForkCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (p : Fin 16) (v : Addr) (m : Nat) (x : PlatformState) : Prop where
  cut : AtCut VisitInvariant w e sig b j m x
  ready : AnswerReady w e sig b (UserResources w) p v m x
  transfer : Transfer (traceWith e sig b) j m
  localFacts : ParkLocal (traceWith e sig b) m x
  queue : QueueCut e sig b m x
  last : Shrinking (traceWith e sig b) m

end Kernel.Proofs.Direct.ProcessFiles
