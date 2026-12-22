import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportQueueProof
import Harness.Proofs.ServiceHttpEqual
import Harness.Proofs.ServiceHttpSize
import Harness.Proofs.ServiceHttpGetLine

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Http Http.Cpu
open ToolsArgs (CStringAt)

def EqualWalk : Prop :=
  ∀ {s : Slot.CPU} {ra : Word} {xs ys : Bytes},
    Saved s 0x2261 1 [ra] → ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    CStringAt s (gpr s 7) xs → CStringAt s (gpr s 6) ys →
    (gpr s 7).toNat + xs.length + 9 ≤ (stackPtr s).toNat →
    (gpr s 6).toNat + ys.length + 9 ≤ (stackPtr s).toNat →
    ∃ u, CertWalk s u ∧ ReadyToStep u ∧ u.RIP = ra ∧ stackPtr u = stackPtr s + 8 ∧
      Kept s u ∧ gpr u 0 = boolWord (equal xs ys) ∧
      Binary.Change s u ((stackPtr s).toNat - 8) (stackPtr s).toNat

def SizeWalk : Prop :=
  ∀ {s : Slot.CPU} {ra : Word} {xs : Bytes},
    Saved s 0x229e 7 [ra] → ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    CStringAt s (gpr s 7) xs →
    (gpr s 7).toNat + xs.length + 57 ≤ (stackPtr s).toNat →
    0 < (dword s 6).toNat → DataWritable s (gpr s 2) 4 →
    (stackPtr s).toNat + 8 ≤ (gpr s 2).toNat →
    ∃ u, CertWalk s u ∧ SizeReturn s u ra (sizeOfField xs (dword s 6).toNat)

structure ByteReturn (s u : Slot.CPU) (ra : Word) (pending : Bytes)
    (byte : Option UInt8) (rest : Bytes) : Prop where
  model : ∃ bs, ∀ more metadata, Http.take ⟨pending,bs ++ more,metadata⟩ =
    byte.map fun x => (x, (⟨rest,more,metadata⟩ : Http.Input))
  ready : ReadyToStep u
  rip : u.RIP = ra
  sp : stackPtr u = stackPtr s + 8
  kept : Kept s u
  delta : InputDelta s u metaPtr.toNat (stackPtr s).toNat
  ahead : ∀ x, byte = some x → ReadAhead u rest
  result : gpr u 0 = readWord byte

structure LineReturn (s u : Slot.CPU) (ra : Word) (xs : Bytes) (i : Nat)
    (ans : Option Bytes) (rest : Bytes) (count : Nat) : Prop where
  model : ∃ bs, Matches getLine xs i bs ans rest count
  ready : ReadyToStep u
  rip : u.RIP = ra
  sp : stackPtr u = stackPtr s + 8
  kept : Kept s u
  delta : InputDelta s u afterLine (stackPtr s).toNat
  result : gpr u 0 = if ans.isSome then 1 else 0
  data : ∀ line, ans = some line → LineData u line rest count

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
