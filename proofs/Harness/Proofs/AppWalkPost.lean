import Harness.Proofs.AppWalk

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.CoreTransfer JobChannel.Startup JobChannel.Gate
open _root_.Harness.Proofs.Headline.Transport
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure PostBack (s u : Slot.CPU) (raw : Bytes) : Prop where
  ready : ReadyToStep u
  rip : u.RIP = pcAt 0x4aed
  sp : stackPtr u = stackPtr s + 8
  kept : Kept s u
  answer : gpr u 0 = BitVec.ofNat 64 raw.length
  bound : raw.length ≤ 0x400000
  bytes : Resident u.external rawPtr raw
  change : Binary.Change s u Secure.dataStart (stackPtr s).toNat
  fixed : Http.Cpu.Fixed s u
  keep : ∀ a : Word, 0x100166691 ≤ a.toNat → a.toNat < 0x100fe7db0 →
    PhysicalMemory.read u.external a = PhysicalMemory.read s.external a
  erased : Resident u.external (localBase s) (List.replicate 1408 0)
  input : Resident u.external inBuf (List.replicate 16396 0)
  line : Resident u.external lineBuf (List.replicate 8193 0)
  arena : Secure.ZeroArena s.external → Secure.ZeroArena u.external

structure PostReturn (s u : Slot.CPU) (z : Socket) (raw : Bytes) : Prop
    extends PostBack s u raw where
  again : raw ≠ [] → SocketAt u z ∧ z.phase = .idle ∧ Secure.Scrubbed u.external

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
