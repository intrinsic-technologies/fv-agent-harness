import Kernel.Proofs.AssemblyRow
import Kernel.Proofs.AssemblyParkLoop
import Kernel.Proofs.ProcessRunExitDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtSchedule slotNum)
open SlotModel.Schedule (stateWord current owner)
open SlotModel.ProcessExit (ExitDispatch exit_history_full)
open RunGuardCold (WaitingScan ParkedCaller ParkEntry ParkPrefix
  costedAfter)
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

def ParkStop : RowPost := fun w e sig b _ i => ParkedCaller w e sig b i

def MayPark : RowPost := fun w e sig b k i l y =>
  AnswerStop w e sig b k i l y ∨ ParkStop w e sig b k i l y

def ExitStop : RowPost := fun w e sig b k i l y =>
  ExitGroupStop w e sig b k i l y ∧ ExitDispatch i (view y)

def ExitedStop : RowPost := fun w e sig b _ i l y =>
  WaitingScan w e sig b l y none 0x2070b2 ∧ AtSchedule (view y) ∧
    ¬ Transport.live ProcessRun.lm y i

structure ExecFreshReady (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (y : PlatformState) : Prop where
  history : ∃ j a cost, Here w e sig b j a ∧ 0 < cost ∧
    Span e sig (CheckedTick w e sig b) j a l y ∧ j+cost ≤ l
  seen : ∃ j ≤ l, (traceWith e sig b j).cpu.CPL = 3
  atSchedule : AtSchedule (view y)
  active : current y.cpu.external = (slotNum i).setWidth 32
  runnable : stateWord y.cpu.external i = 1
  fresh : ∃ entry sp, RoleLoader.Context y.cpu.external i entry sp ∧
    entry.toNat < 2^47 ∧ sp.toNat < 2^47
  unowned : owner y.cpu.external = 0xffffffff
  image : PeerImage y.cpu.external i
  others : ∀ v, v ≠ i → Transport.live ProcessRun.lm y v →
    PeerImage y.cpu.external v ∧ PeerStatus y.cpu.external v
  selected : SlotModel.Selected w e i y
  data : UserAccess.OrdinaryData y.cpu
  conditions : UserRun.Conditions w sig l y
  common : Commons w e sig b l y
  registered : RunService.Registration e sig b l y
  resources : UserResources w y

def ExecStop : RowPost := fun w e sig b k i l y =>
  AnswerStop w e sig b k i l y ∨ ExecFreshReady w e sig b i l y ∨ ExitedStop w e sig b k i l y

def ScanStop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun l y =>
  VisitAt w e sig b (familyPoll w e sig b) l y ∨
    ∃ u ret idle first n flag, ParkEntry w e sig b u ret idle first n flag l y ∧
      ParkPrefix first n y.cpu.external

end Kernel.Proofs.Direct.Assembly.Slice
