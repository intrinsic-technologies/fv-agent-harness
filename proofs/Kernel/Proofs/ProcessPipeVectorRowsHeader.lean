import Kernel.Proofs.ProcessPipeVectorRowsLookup
import Kernel.Proofs.ProcessPipeVectorRowsSource
import Kernel.Proofs.ChildKeepWide

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector.Rows.Wide
section Prefix
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysRead
open Kernel.Proofs.Direct.SlotModel.SysRead.Secure
open Kernel.Proofs.Direct.PrepCopy.Pipe (countAddr delta)
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev PrefixTrack (w : InitialWorld) (C : Prop) (i : Fin 16) :=
  SlotModel.HighCert.ATrackTP w C ChildKeep.Wide.ParkKeep (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i)

def Lookup : Prop :=
  ∀ {w : InitialWorld} {C : Prop} {i : Fin 16} {s ret : Addr} {x : View},
    valid w → (C → i ≠ 0) → SysRead.Caller s ret x → SysRead.Stack s → Resident x.ram i →
    Files w x.ram → x.regs[7] = proc KernelLinkMap.pinned i →
    ∃ pending n, PrefixTrack w C i n x (Cut pending i s ret x)

structure PrefixPieces : Prop where
  copy : ∀ {w : InitialWorld} {C : Prop} {m : Ram} {i : Fin 16} {s : Addr},
    valid w → (C → i ≠ 0) → ∀ (file : Bool), SysRead.Stack s → Resident m i →
    ∀ (va len : Addr), len.toNat ≤ 4096 →
    ∃ n, ∀ {x : View}, x.pc = copyPC file → SysRead.Source m i s va len x →
      PrefixTrack w C i n x (SysRead.Copied file i s va len x)
  ring : ∀ {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
      {s ret : Addr} {x y : View} {i p : Fin 16} {n : Nat},
    SysRead.Caller s ret x → SysRead.Stack s → x.regs[7] = proc KernelLinkMap.pinned i →
    0 < n → n ≤ 4096 → Guarded false s ret (delta p) (bump n) 0 x y →
    SlotModel.HighCert.ATrackTP w C ChildKeep.Wide.ParkKeep D J (4+(7*n+4)) y
      (fun z => Buffered false i s ret (countAddr p) (bump n) x z ∧
        PrepCopy.Pipe.ReadPost p n y z)
  file : ∀ {w : InitialWorld} {C : Prop} {i : Fin 16} {s ret : Addr} {x : View} {j : Fin 128},
    valid w → (C → i ≠ 0) → SysRead.Caller s ret x → SysRead.Stack s → Resident x.ram i →
    x.regs[7] = proc KernelLinkMap.pinned i → FsRun.Read.Source w x (inode x.ram j) →
    ∃ k, ∀ {y : View}, y.pc = 0x202672 → Args s x j y →
      PrefixTrack w C i k y (FileResult i j s ret x)

end Prefix

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.VectorIO
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev CheckedRows (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (j : Nat) (a : PlatformState) : Check := fun t y z o =>
  ProcessPipeVector.Rows.CheckedRows w e sig C J j a t y z o ∧
    Frame ChildKeep.Headers y.cpu.external z.cpu.external

def Checks (withSource : Bool) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (C : Prop) (J : Addr → UInt8 → Prop)
    (i : Fin 16) (x : View) (_write : Bool) (j : Nat) (a : PlatformState) : Check :=
  if withSource then fun t y z o =>
    CheckedRows w e sig C J j a t y z o ∧ ChildVector.ReadSource i x t y z o
  else CheckedRows w e sig C J j a

def Scalar (withSource : Bool) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Fin 16} {s ret : Addr} {j : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    (C → i ≠ 0) → SlotModel.SysRead.Caller s ret (view a) → SlotModel.SysRead.Stack s →
    SlotModel.SysRead.Resident a.cpu.external i → SlotModel.SysRead.Files w a.cpu.external →
    (view a).regs[7] = Transport.proc KernelLinkMap.pinned i → ret ≠ 0x202520 →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (Checks withSource w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) i (view a) false j a) n j a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (SlotModel.SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

def Read (withSource : Bool) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Fin 16} {s ret : Addr} {j : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → Caller s ret (view a) → Env i s (view a) →
    (C → i ≠ 0) → SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    FsRun.RuntimeTables w a.cpu.external → HighCopy.PoolBacked a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (Checks withSource w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) i (view a) false j a) n j a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (ReadvDoneS w s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

end Kernel.Proofs.Direct.ProcessPipeVector.Rows.Wide
