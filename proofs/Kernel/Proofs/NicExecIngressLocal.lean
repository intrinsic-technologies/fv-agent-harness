import Kernel.Proofs.NicExecIngressRound
import Kernel.Proofs.NicExecIngressReturn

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
open Kernel.Spec.Elf

def SilentBoot (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop :=
  let s := traceWith e sig b
  (MacLog.PreUser s k ∧ MacLog.Complete w (MacLog.stores e sig b) (k+1) ∧
    Span e sig (Assembly.Tick w e sig b) 0 b (k+1) (s (k+1)) ∧
    (obsWith e sig b k).uartWrites = [])

def Remainder (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop :=
  let s := traceWith e sig b
  (∃ d ≤ k, Kernel.Proofs.Checked.FirstUser s d ∧ InstalledAt w e sig b d ∧ Here w e sig b d (s d) ∧
    Chosen FirstStop w e sig b d (s d) ∧ RunService.Registration e sig b d (s d) ∧
    ¬ Program (s d)) ∨
  ∃ l ≤ k, Completed w e e sig b b l ∧ Here w e sig b l (s l) ∧
    LaterUser w e sig b l (s l) 1 ∧ RunService.Registration e sig b l (s l) ∧
    (¬ PidCode 1 (s l) ∨
      (PidCode 1 (s l) ∧ ∃ m ≤ k, Span e sig (Compared w e sig b) l (s l) m (s m) ∧
        ∃ j, l+1 ≤ j ∧ NextVisit w e sig b 1 (bump (elfEntry w.elfController)) 0x103feffc0
          j m (s m)))

theorem Context.peerCase (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y)
    (done : Completed w e e sig b b l) (le : l ≤ k)
    (back : PrivateBacked (traceWith e sig b l).cpu.external) :
    AtTick w e rx sig b k x y ∨ Remainder w e sig b k := by
  obtain ⟨here,later,_,_⟩ := done.later
  by_cases mapped : PidCode 1 (traceWith e sig b l)
  · rcases ctx.afterVisit back done le mapped with tick | next
    · exact .inl tick
    exact .inr (.inr ⟨l,le,done,here,later,later.registered,.inr ⟨mapped,next⟩⟩)
  exact .inr (.inr ⟨l,le,done,here,later,later.registered,.inl mapped⟩)

def Required (w : InitialWorld) (e : PlatformEnv) (rx : Rx) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) : Prop :=
  (x.cpu.CPL = 3 → (retiredMemory e (raiseSignal (sig k) x)).isSome =
    (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome) ∧
  ∀ t u, BusStep e (raiseSignal (sig k) x) t → Preserved w x t →
    BusStep (withRx e rx) (raiseSignal (sig k) y) u → Preserved w y u →
    Effects Assembly.IngressCondition w e rx sig b k x y t u

theorem AtTick.required (tick : AtTick w e rx sig b k x y) : Required w e rx sig b k x y :=
  ⟨tick.1,fun t u left _ right _ => tick.2 t u left right⟩

end Kernel.Proofs.Direct.RunIngress
