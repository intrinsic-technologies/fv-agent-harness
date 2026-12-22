import Harness.Proofs.Controller.DriveSpill
import Harness.Proofs.Controller.DriveConstants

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

omit [Bindings] in
theorem nibbles (c : UInt8) :
    (word32 c.toNat >>> 4).setWidth 64 = word (c.toNat/16) ∧
    (word32 c.toNat &&& 15).setWidth 64 = word (c.toNat%16) := by
  have check : ∀ n : Fin 256,
      (word32 n.val >>> 4).setWidth 64 = word (n.val/16) ∧
      (word32 n.val &&& 15).setWidth 64 = word (n.val%16) := by decide +kernel
  exact check ⟨c.toNat,c.toNat_lt⟩

omit [Bindings] in
theorem digitPtr (x : Word) (i : Nat) : word i + (x <<< 0) + 0 = bump x i := by
  rw [BitVec.shiftLeft_zero,plus_zero,BitVec.add_comm]; rfl

def tokenAddr : Word := escapeSP+2
def escapeBP : Word := escapeSP+48

theorem tokenRead (m : Storage s) (i : Nat) (lt : i < 6) :
    DataReadable s (bump tokenAddr i) 1 := by
  refine m.stack.read _ _ ?_
  right
  have h : 0x103fef000 ≤ tokenAddr.toNat ∧ tokenAddr.toNat + 6 ≤ 0x103ff0000 := by decide
  unfold highStack
  rw [bumpNat (by omega)]
  omega

end Writing

end JobChannel.Controller
