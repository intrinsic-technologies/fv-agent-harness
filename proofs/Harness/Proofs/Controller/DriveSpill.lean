import Harness.Proofs.Controller.DriveAlong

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

variable [Separate σ]

theorem At.spill {w : BitVec n} (p : At img s i sp)
    (st : Compiled.PutBlock s t j x w)
    (lo : bottom.toNat ≤ x.toNat := by decide)
    (hi : x.toNat+n/8 ≤ upper sp := by decide)
    (inside : internal (pcAt i).toNat := by decide) : Along img s t j sp :=
  p.stored ((Delta.stack st.change lo).widen hi) st.ready st.rip st.regs st.checked inside

theorem At.byte {w : BitVec 8} (p : At img s i sp)
    (st : Compiled.PutByte s t j x w)
    (lo : bottom.toNat ≤ x.toNat := by decide)
    (hi : x.toNat+1 ≤ upper sp := by decide)
    (inside : internal (pcAt i).toNat := by decide) : Along img s t j sp :=
  p.stored ((Delta.stack st.change lo).widen hi) st.ready st.rip st.regs st.checked inside

end Writing

end JobChannel.Controller
