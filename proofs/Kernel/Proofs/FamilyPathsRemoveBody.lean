import Kernel.Proofs.FamilyPathsRemovePut
import Kernel.Proofs.FamilyPathsMkdirPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt toEntry)
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables TableBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

def Kind.number : Kind → Nat
  | .rmdir => 13
  | .unlink => 14

theorem entryTables {nr : Nat}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (rd : SlotModel.Ready w e h) : RuntimeTables w (view h).ram := by
  have rt : RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => hp.input)
  have tabs : Frame TableBytes a.cpu.external h.cpu.external :=
    (toEntry fresh hd mt).mono fun _ hp =>
      ⟨hp.records.input,SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  exact rt.fields tabs fun p lo hi _ => rd.present p (Records.input ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
