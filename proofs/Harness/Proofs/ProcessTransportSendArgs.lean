import Harness.Proofs.ProcessTransportMac
import Harness.Proofs.SpecSupport.Network.TCP.Packet
import Harness.Proofs.Broker.CopyState

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Network JobChannel.Network.TCP Kernel.Spec.PacketFilter

def txCounter : Word := 0x10002f2d8
def rcvLength : Word := 0x10002f2a8
def rcvNext : Word := 0x10005f90c

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

structure SendArgs (s : X86.State σ) (h : Stamp) (bs : Bytes) : Prop where
  seq : dword s 7 = BitVec.ofNat 32 h.seq
  flags : dword s 6 = h.flags.toBitVec.setWidth 32
  len : gpr s 1 = BitVec.ofNat 64 bs.length
  fits : h.size bs ≤ 1480
  payload : bs ≠ [] → ByteSource s (gpr s 2) bs ∧ (gpr s 2).toNat + bs.length ≤ txf.toNat

structure SendRoute (s : X86.State σ) (cfg : FilterConfig) : Prop where
  next : Resident s.external (config+6) (Fixture.mac cfg.nextHopMac)
  nic : Resident s.external config (Fixture.mac cfg.nicMac)
  src : memLoad s.external (config+12) 32 = cfg.localIpBe.toBitVec
  dst : memLoad s.external (config+16) 32 = cfg.providerIpBe.toBitVec
  port : memLoad s.external (config+20) 16 = cfg.providerPort.toBitVec

theorem SendRoute.keep {cfg : FilterConfig} {lo hi : Nat} (r : SendRoute s cfg)
    (change : Binary.Change s t lo hi) (bound : config.toNat + 22 ≤ lo) :
    SendRoute t cfg := by
  have d := change.expand bound (Nat.le_refl _)
  exact ⟨d.resident r.next (by change (config+6).toNat + 6 ≤ _; decide) (by decide),
    d.resident r.nic (by change config.toNat + 6 ≤ _; decide) (by decide),
    (Http.Cpu.loadBefore d _ _ (by decide) (by decide)).trans r.src,
    (Http.Cpu.loadBefore d _ _ (by decide) (by decide)).trans r.dst,
    (Http.Cpu.loadBefore d _ _ (by decide) (by decide)).trans r.port⟩

structure StampAt (s : X86.State σ) (h : Stamp) : Prop where
  port : memLoad s.external localPort 16 = h.port.toBitVec
  id : memLoad s.external txCounter 64 = BitVec.ofNat 64 h.id
  ack : BitVec.ofNat 32 h.ack =
    if h.flags &&& 16 = 0 then 0 else memLoad s.external rcvNext 32
  size : (memLoad s.external rcvLength 64).toNat ≤ 65536
  window : h.window.toNat = min (65536 - (memLoad s.external rcvLength 64).toNat) 16384

theorem SendArgs.empty (h : Stamp) (seq : dword s 7 = BitVec.ofNat 32 h.seq)
    (flags : dword s 6 = h.flags.toBitVec.setWidth 32) (len : gpr s 1 = 0) :
    SendArgs s h [] := by
  refine ⟨seq,flags,len,?_,fun ne => (ne rfl).elim⟩
  unfold Stamp.size Stamp.options
  cases h.syn <;> decide

end JobChannel.HTTPS.Agent.ServiceElf.Transport
