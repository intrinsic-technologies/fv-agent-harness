import Harness.Proofs.ProcessTransportIpFinal
import Harness.Proofs.ProcessTransportTcpHeader
import Harness.Proofs.ProcessTransportStable

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP JobChannel.Network.Fixture Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig}
    {n : Nat} {vs : List Word} {h : Stamp} {bs : Bytes}

structure Headers (s t : X86.State σ) (n : Nat) (vs : List Word)
    (cfg : FilterConfig) (h : Stamp) (bs : Bytes) : Prop where
  frame : Fr t 0x61e n vs
  path : CertWalk s t
  sp : stackPtr t = stackPtr s
  kept : Kept s t
  delta : Binary.Change s t (txf+12).toNat (bodyPtr h).toNat
  addr : AddressRegs t cfg
  first : Resident t.external txf (link cfg h (h.size bs))
  tcp : Resident t.external (txf+34) (emptyHeader cfg h)

omit [Bindings] in
theorem bodyBound (fit : h.size bs ≤ 1480) :
    (bodyPtr h).toNat + bs.length ≤ txf.toNat + 1514 := by
  rw [bodyPtr_eq]
  unfold Stamp.size at fit
  omega

theorem buildHeaders [Separate σ] (p : Fr s 0x494 n vs)
    (access : GlobalAccess s) (space : Locals s (gpr s 5))
    (route : SendRoute s cfg) (stamp : StampAt s h)
    (macs : Resident s.external txf (mac cfg.nextHopMac ++ mac cfg.nicMac))
    (size : gpr s 12 = BitVec.ofNat 64 (h.size bs)) (fit : h.size bs ≤ 1480)
    (buffer : gpr s 15 = txf)
    (seq : memLoad s.external (localAt (gpr s 5) 52) 32 = BitVec.ofNat 32 h.seq)
    (header : memLoad s.external (localAt (gpr s 5) 80) 64 = twice (synMask h.flags) + 20)
    (flags : gpr s 13 = (h.flags.toBitVec.setWidth 32).setWidth 64)
    (option : gpr s 3 = synMask h.flags) :
    ∃ t, Headers s t n vs cfg h bs := by
  have start : At s 0x494 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,wa,ka,da,addr,ipBytes,port⟩ := buildIp start access access.txSpace
    route stamp size fit buffer macs
  have bp := ka 5 (by decide)
  have la : Locals a (gpr a 5) := by rw [bp]; exact space.move da
  have high := space.low
  have limit : (txf+36).toNat + 80 ≤ (gpr s 5).toNat := by
    have : (txf+36).toNat ≤ Binary.floor := by decide
    omega
  have sa := (space.stable da limit 52 32).trans seq
  have ha := (space.stable da limit 80 64).trans header
  obtain ⟨t,pt,wt,kt,dt,atEnd,first,tcp⟩ := buildTcpHeader pa (access.keep da) la
    (route.keep da (by decide)) (stamp.keep da (by decide) (by decide))
    (by rw [bp]; exact sa) (by rw [bp]; exact ha)
    ((ka 13 (by decide)).trans flags) ((ka 3 (by decide)).trans option) addr ipBytes port
  have low : (txf+36).toNat ≤ (bodyPtr h).toNat := by
    rw [bodyPtr_eq]
    exact Nat.le_trans (by decide : (txf+36).toNat ≤ txf.toNat + 54) (Nat.le_add_right _ _)
  have change : Binary.Change s t (txf+12).toNat (bodyPtr h).toNat :=
    (da.expand (Nat.le_refl _) low).then (dt.expand (by decide) (Nat.le_refl _))
  have bound : (bodyPtr h).toNat ≤ (stackPtr s).toNat := by
    have := bodyBound fit
    have := p.bank.free.low
    have : txf.toNat + 1514 ≤ Binary.floor := by decide
    omega
  have sp : stackPtr t = stackPtr s := (kt 4 (by decide)).trans (ka 4 (by decide))
  refine ⟨t,⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.next sp change bound⟩,
    wa.join wt,sp,?_,change,atEnd,first,tcp⟩
  have free : ∀ r ∈ preserved, r ∉ ([1,2,7] : List Reg) ∧
      r ∉ ([0,1,6,7,8,9,10] : List Reg) := by decide
  intro r hr
  rw [kt r (free r hr).1,ka r (free r hr).2]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
