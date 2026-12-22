import Kernel.Proofs.ProcessFilesInitial
import Kernel.Proofs.ProcessSwitchFault

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (skipWord ParkedBytes)
open SlotModel.SysTransition (IssuedCall AtSchedule)
open Assembly.Slice (UserResources)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false

structure ServiceAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k j l : Nat) : Prop where
  boot : Booted pin w e b
  first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k
  covered : CoveredPrefix e sig b l
  start : k ≤ j
  lt : j < l
  user : ProcessView.User (traceWith e sig b) l 1
  entry : PhysicalEntry LiveQueueVisits w e sig b j 0
  topology : Transport.initialTopology ProcessView.link (traceWith e sig b) k
  records : Frame FsRun.Records (traceWith e sig b k).cpu.external (traceWith e sig b j).cpu.external
  initial : ProcessFiles.Initial (traceWith e sig b j).cpu.external
  cap : Transport.procField ProcessView.link (traceWith e sig b j) 0 ProcessView.link.procFsCapOff = 0
  fork : Transport.procField ProcessView.link (traceWith e sig b j) 0 ProcessView.link.procCanForkOff = 0

def ServiceEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (a : PlatformState) : Prop :=
  (∃ r, AnswerReady w e sig b (UserResources w) 0 r t a) ∨
  ParkedCaller w e sig b 0 t a ∨
  (WaitingScan w e sig b t a none 0x2070b2 ∧ AtSchedule (view a) ∧ skipWord a.cpu.external 0) ∨
  (∃ ret, ParkFacts w e sig b none ret false t a ∧ ParkChoice 1 ret (view a))

def ServiceCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j l : Nat) : Prop :=
  ∃ t, ∃ a : PlatformState, j < t ∧ t ≤ l ∧ ProcessFiles.Initial a.cpu.external ∧
    Frame (ParkedBytes 1) (traceWith e sig b j).cpu.external a.cpu.external ∧
    ServiceEnd w e sig b t a

def ServiceCase (which : Nat → Prop) : Prop :=
  ∀ {w e sig b k j l n ip}, ServiceAt w e sig b k j l → IssuedCall w e sig b j 0 n ip →
    which (regRax (traceWith e sig b j).cpu).toNat → ServiceCut w e sig b j l

def ServiceTrap : Prop :=
  ∀ {w e sig b k j l}, ServiceAt w e sig b k j l →
    UserRun.AtTrap w sig (j+1) 0 (traceWith e sig b (j+1)) → ServiceCut w e sig b j l

end Kernel.Proofs.Direct.ProcessSetup
