import Harness.Proofs.ProcessSlotStoreSpec

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

variable {home : Window.Home} {live : Window.Present}

def movLoadForm (guest _phys : Bindings) (known : Nat → Bool)
    (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) : Prop :=
  letI := guest
  ∃ (rex : UInt8) (reg : BitVec 3) (am : AddrMode),
    RexWPrefix rex.toBitVec ∧ am.Valid ∧ rexX rex.toBitVec = am.rexX ∧
    rexB rex.toBitVec = am.rexB ∧ bytes = rex :: 0x8B :: am.modrm reg :: am.tail ∧
    DataLoadPre s.RIP (fun u => am.addr u (offsetBy s.RIP (movLoadLen am))) 8 s ∧
    ∀ i, next i = true → known i = true

def movStoreForm (guest _phys : Bindings) (known : Nat → Bool)
    (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) : Prop :=
  letI := guest
  ∃ (rex : UInt8) (reg : BitVec 3) (am : AddrMode),
    RexWPrefix rex.toBitVec ∧ am.Valid ∧ rexX rex.toBitVec = am.rexX ∧
    rexB rex.toBitVec = am.rexB ∧ bytes = rex :: 0x89 :: am.modrm reg :: am.tail ∧
    DataStorePre s.RIP (storeAddrAt s.RIP am (3 + am.tail.length)) 8 s ∧
    ∀ i, next i = true → known i = true

def MovLoadTransport : Prop := SlotTransportFor movLoadForm
def MovStoreTransport : Prop := SlotTransportFor movStoreForm

end Harness.Proofs.ProcessSlotTransport
