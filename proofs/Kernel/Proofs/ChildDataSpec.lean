import Kernel.Proofs.ProcessPipeCallWriteStore
import Kernel.Proofs.UserStateRegion

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Kernel.Proofs.Direct.ChildData
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Slot BytesAt link)
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel.DwordCompare

def word (s : TraceStates) (p : Fin 16) (t d : Nat) : Nat :=
  (ramReadU32 (s t).cpu.external (Transport.pipeAddr link p.val + BitVec.ofNat 64 d)).toNat

def payload (s : TraceStates) (p : Fin 16) (t : Nat) : List UInt8 :=
  let size := word s p t 16
  let head := word s p (t+1) 12
  List.ofFn fun i : Fin (word s p (t+1) 16 - size) =>
    ramReadByte (s (t+1)).cpu.external (Transport.pipeAddr link p.val +
      BitVec.ofNat 64 (24 + (head + size + i.val) % 4096))

def Store (s : TraceStates) (p : Fin 16) (t : Nat) (x : View)
    (i : Slot) (sp ret : Addr) : Prop :=
  ∃ y r, Write.Staged x i sp ret (FsRun.Create.delta p.val) true y ∧
    (Pipe.count y.ram p).toNat + Write.count x.regs[1] ≤ 4096 ∧
    Pipe.WriteBytes p y.ram (Write.count x.regs[1]) r ∧
    Frame FsRun.Records r (s t).cpu.external ∧
    Frame FsRun.Records (Pipe.writeRam p (Write.count x.regs[1]) y.ram r) (s (t+1)).cpu.external

structure Measured (s : TraceStates) (p : Fin 16) (j t : Nat) (i : Slot) (x : View) : Prop where
  before : word s p t 16 = (Pipe.count x.ram p).toNat
  after : word s p (t+1) 16 = (Pipe.count x.ram p).toNat + Write.count x.regs[1]
  writers : word s p t 8 ≠ 0
  size : (payload s p t).length = min x.regs[1].toNat 4096
  bytes : BytesAt (s j) i x.regs[2].toNat (payload s p t)

def StoreData : Prop :=
  ∀ {w : InitialWorld} {s : TraceStates} {p i : Fin 16} {j t : Nat}
    {x : View} {sp ret : Addr},
    Write.Source w i sp ret x → Write.PipePath i (sp+80) ret x p →
    UserState.Tree (s j).cpu.external i →
    Frame (UserState.Reads i) (s j).cpu.external x.ram →
    Store s p t x i sp ret → Measured s p j t i x

end Kernel.Proofs.Direct.ChildData
