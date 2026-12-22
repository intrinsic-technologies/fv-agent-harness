import Harness.Proofs.Controller.DriveConstants
import Harness.Proofs.Controller.Prologue

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

structure Opened (img : ByteArray) (s t : X86.State σ) (i j : Nat) (sp : Word) : Prop where
  here : At img t i sp
  route : CheckedTravel s t
  change : Binary.Change s t sp.toNat (stackPtr s).toNat
  previous : Upper t (sp+8) (savedMain s [pcAt j])
  bp : gpr t 5 = sp+48
  rdi : gpr t 7 = gpr s 7
  rsi : gpr t 6 = gpr s 6
  rdx : gpr t 2 = gpr s 2

theorem Opened.delta (p : Opened img s t i j sp) (le : bottom.toNat ≤ sp.toNat := by decide) :
    Delta s t (stackPtr s).toNat := .stack p.change le

theorem Opened.buf (p : Opened img s t i j sp) (b : Buffer s d)
    (le : bufferEnd ≤ sp.toNat := by decide) : Buffer t d :=
  b.later p.change le (Nat.le_of_lt sp.isLt)

end Writing

end JobChannel.Controller
