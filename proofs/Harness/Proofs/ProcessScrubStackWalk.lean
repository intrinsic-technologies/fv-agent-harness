import Harness.Proofs.Broker.Change

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]

inductive StableWalk (top : Nat) : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : StableWalk top s s
  | cons {s u t : X86.State σ} (step : stepTo s u)
      (kept : ∀ x : BitVec 64, top ≤ x.toNat →
        PhysicalMemory.read u.external x = PhysicalMemory.read s.external x)
      (tail : StableWalk top u t) : StableWalk top s t

namespace StableWalk
variable {top larger : Nat} {s u t : X86.State σ}

theorem one (step : stepTo s u)
    (kept : ∀ x : BitVec 64, top ≤ x.toNat →
      PhysicalMemory.read u.external x = PhysicalMemory.read s.external x) :
    StableWalk top s u :=
  .cons step kept (.nil _)

theorem still (step : stepTo s u) (mem : u.external = s.external) :
    StableWalk top s u :=
  .one step (fun _ _ => by rw [mem])

theorem change [MemoryModel σ] [DataModel σ] {lo hi : Nat}
    (step : stepTo s u) (ch : Binary.Change s u lo hi) (le : hi ≤ top) :
    StableWalk top s u :=
  .one step (fun x hx => ch.other x (.inr (Nat.le_trans le hx)))

theorem join (left : StableWalk top s u) (right : StableWalk top u t) :
    StableWalk top s t := by
  induction left with
  | nil => exact right
  | cons step kept _ ih => exact .cons step kept (ih right)

theorem mono (walk : StableWalk top s t) (le : top ≤ larger) : StableWalk larger s t := by
  induction walk with
  | nil => exact .nil _
  | cons step kept _ ih => exact .cons step (fun x hx => kept x (Nat.le_trans le hx)) ih

end StableWalk
end JobChannel.HTTPS.Agent.ServiceElf.Transport
