import Harness.Proofs.ServiceSecureWallBounds
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

namespace Wall
variable [Separate σ] {ra x : Word} {value : Clock.Reading}

def OptionalOut (s : X86.State σ) (x : Word) : Prop :=
  x ≠ 0 → DataWritable s x 8 ∧ Launch.Machine.textEnd ≤ x.toNat ∧
    (x.toNat + 8 + 56 ≤ (stackPtr s).toNat ∨ (stackPtr s).toNat + 8 ≤ x.toNat)

structure Output (s t : X86.State σ) (x val : Word) : Prop where
  change : Binary.Change s t x.toNat (x.toNat+8)
  absent : x = 0 → t.external = s.external
  present : x ≠ 0 → memLoad t.external x 64 = val

variable [StackModel σ]

structure Result (env : Environment σ) (s t : X86.State σ) (value : Clock.Reading) : Prop where
  path : ∃ a b, Mixed env s t [.syscall a b] ∧ Response a b value
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  answer : gpr t 0 = seconds value
  arena : gpr s 7 = 0 → ZeroArena s.external → ZeroArena t.external
  changes : ∃ u, Delta s u (stackPtr s).toNat ∧ SameFlags s u ∧ Output u t (gpr s 7) (seconds value)

end Wall
end JobChannel.HTTPS.Agent.ServiceElf.Secure
