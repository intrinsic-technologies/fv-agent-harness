import Harness.Proofs.Controller.Frame
import Harness.Proofs.Broker.Arena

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

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ]

structure Storage (s : X86.State σ) : Prop where
  data : ∀ x : Word, ∀ n : Nat, seenAddr.toNat ≤ x.toNat →
    x.toNat+n ≤ seenAddr.toNat+0x3450a0 → DataReadable s x n ∧ DataWritable s x n
  stack : Arena s

theorem Storage.move (h : Storage s) (ch : Binary.Change s t lo hi) : Storage t :=
  ⟨fun x n a b => ⟨ch.read (h.data x n a b).1,ch.write (h.data x n a b).2⟩,
    h.stack.move ch⟩

theorem Storage.read (h : Storage s) (x : Word) (n : Nat)
    (l : seenAddr.toNat ≤ x.toNat := by decide)
    (r : x.toNat+n ≤ seenAddr.toNat+0x3450a0 := by decide) :
    DataReadable s x n := (h.data x n l r).1

theorem Storage.write (h : Storage s) (x : Word) (n : Nat)
    (l : seenAddr.toNat ≤ x.toNat := by decide)
    (r : x.toNat+n ≤ seenAddr.toNat+0x3450a0 := by decide) :
    DataWritable s x n := (h.data x n l r).2

theorem Storage.frame (h : Storage s) (sp : stackPtr s = driveSP)
    (p : Placed img s i) : FrameAt img s i 2 [] :=
  ⟨p,⟨by rw [sp]; exact h.stack.lower _ _,trivial⟩⟩

end JobChannel.Controller
