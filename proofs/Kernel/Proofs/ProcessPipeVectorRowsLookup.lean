import Kernel.Proofs.ChildKeep
import Kernel.Proofs.ChildVectorRead
import Kernel.Proofs.SysTransitionReadBodyPublic

namespace Kernel.Proofs.Direct.ProcessPipeVector.Rows
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysRead
open Kernel.Proofs.Direct.SlotModel.SysRead.Secure
open Kernel.Proofs.Direct.PrepCopy.Pipe (countAddr delta)
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev PrefixTrack (w : InitialWorld) (C : Prop) (i : Fin 16) :=
  SlotModel.HighCert.ATrackTP w C ChildKeep.ParkKeep (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i)

def Decoded (i : Fin 16) (x z : View) : Prop :=
  ∀ p, z.regs[12] = countAddr p → ChildVector.selected16 x.ram i x.regs[6] p false

def Cut (pending : Bool) (i : Fin 16) (s ret : Addr) (x z : View) : Prop :=
  if pending then ReadStop true (SysRead.Post i s ret x) z ∧ Decoded i x z
  else SysRead.Post i s ret x z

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
    SlotModel.HighCert.ATrackTP w C ChildKeep.ParkKeep D J (4+(7*n+4)) y
      (fun z => Buffered false i s ret (countAddr p) (bump n) x z ∧
        PrepCopy.Pipe.ReadPost p n y z)
  file : ∀ {w : InitialWorld} {C : Prop} {i : Fin 16} {s ret : Addr} {x : View} {j : Fin 128},
    valid w → (C → i ≠ 0) → SysRead.Caller s ret x → SysRead.Stack s → Resident x.ram i →
    x.regs[7] = proc KernelLinkMap.pinned i → FsRun.Read.Source w x (inode x.ram j) →
    ∃ k, ∀ {y : View}, y.pc = 0x202672 → Args s x j y →
      PrefixTrack w C i k y (FileResult i j s ret x)

end Kernel.Proofs.Direct.ProcessPipeVector.Rows
