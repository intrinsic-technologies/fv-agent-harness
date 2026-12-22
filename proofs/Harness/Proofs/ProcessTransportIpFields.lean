import Harness.Proofs.ProcessTransportAddresses

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

theorem idBytes (id : Nat) : be16 (BitVec.ofNat 64 id).toNat = be16 id := by
  rw [BitVec.toNat_ofNat,be16,be16]
  congr 1
  · apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8,UInt8.toNat_ofNat']
    omega
  · congr 1
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8,UInt8.toNat_ofNat']
    omega

theorem expectedPrefix (h : Stamp) (n : Nat) (fits : n ≤ 1480) :
    prefixBytes (BitVec.ofNat 64 n) (BitVec.ofNat 64 h.id) =
      [8,0] ++ (ipStart h n ++ [0,0]) := by
  have len : (ipLengthWord (BitVec.ofNat 64 n)).toNat = 20+n := by
    rw [ipLengthWord,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    change (n % 2^64 + 20) % 2^64 % 2^32 % 2^64 = _
    omega
  rw [prefixBytes,len,idBytes]
  rfl

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig} {h : Stamp} {n : Nat}

structure AddressRegs (s : X86.State σ) (cfg : FilterConfig) : Prop where
  src : dword s 9 = cfg.localIpBe.toBitVec
  dst : dword s 10 = cfg.providerIpBe.toBitVec
  hiSrc : dword s 0 = cfg.localIpBe.toBitVec >>> 16
  hiDst : dword s 6 = cfg.providerIpBe.toBitVec >>> 16

def ipBlank (cfg : FilterConfig) (h : Stamp) (n : Nat) :=
  ipStart h n ++ [0,0] ++ addresses cfg

theorem ipFields [Separate σ] (p : At s 0x494) (r : TxSpace s)
    (counter : DataReadable s txCounter 8)
    (src : DataReadable s (config+12) 4) (dst : DataReadable s (config+16) 4)
    (route : SendRoute s cfg) (stamp : StampAt s h)
    (size : gpr s 12 = BitVec.ofNat 64 n) (fits : n ≤ 1480) :
    ∃ t, At t 0x50e ∧ Placed s t (txf+12) ([8,0] ++ ipBlank cfg h n) ∧
      AddressRegs t cfg ∧ dword t 7 = 0 ∧ gpr t 8 = -2 ∧ Keep s t [0,1,6,7,8,9,10] := by
  obtain ⟨a,pa,ka,w⟩ := ipPrefix p r counter
  rw [size,stamp.id,expectedPrefix h n fits] at w
  have ra := route.keep w.delta (by decide)
  obtain ⟨b,pb,wb,vb,hb,kb⟩ := localAddress pa (r.move w.delta) (w.delta.read src)
  rw [ra.src] at wb vb hb
  have rb := ra.keep wb.delta (by decide)
  obtain ⟨c,pc,wc,vc,hc,kc⟩ := remoteAddress pb ((r.move w.delta).move wb.delta)
    (wb.delta.read (w.delta.read dst))
  rw [rb.dst] at wc vc hc
  obtain ⟨t,pt,zero,idx,kt⟩ := ipInit pc
  have ips := wb.append wc (by change (txf+30).toNat = (txf+26).toNat+4; decide)
  have both := w.append ips (by change (txf+26).toNat = (txf+12).toNat+14; decide)
  refine ⟨t,pt.toAt,?_,⟨?_,?_,?_,?_⟩,zero,idx,?_⟩
  · exact both.after pt
  · unfold dword
    rw [kt 9 (by decide),kc 9 (by decide)]
    exact vb
  · unfold dword
    rw [kt 10 (by decide)]
    exact vc
  · unfold dword
    rw [kt 0 (by decide),kc 0 (by decide)]
    exact hb
  · unfold dword
    rw [kt 6 (by decide)]
    exact hc
  · intro j free
    have good : ∀ i : Reg, i ∉ ([0,1,6,7,8,9,10] : List Reg) →
        i ∉ ([7,8] : List Reg) ∧ i ∉ ([10,6,1] : List Reg) ∧
        i ∉ ([9,0,1] : List Reg) ∧ i ∉ ([0] : List Reg) := by decide
    obtain ⟨x,y,z,a⟩ := good j free
    rw [kt j x,kc j y,kb j z,ka j a]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
