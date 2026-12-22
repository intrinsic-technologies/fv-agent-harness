import Harness.Proofs.ProcessTransportIpFields
import Harness.Proofs.ProcessTransportInsert
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig} {h : Stamp} {n : Nat}

theorem ipFinal [Separate σ] (p : At s 0x50e) (g : GlobalAccess s)
    (input : Resident s.external (txf+14) (ipBlank cfg h n))
    (index : gpr s 8 = -2) (init : dword s 7 = 0) (buffer : gpr s 15 = txf)
    (port : memLoad s.external localPort 16 = h.port.toBitVec) :
    ∃ t, At t 0x563 ∧ CertWalk s t ∧ Keep s t [7,1,8] ∧
      Binary.Change s t (txf+24).toNat (txf+36).toNat ∧
      Resident t.external (txf+14) (ip cfg h n) ∧
      Resident t.external (txf+34) (be16 h.port.toNat) := by
  have pos : ipPtr s = txf+14 := by rw [ipPtr,index,buffer]; rfl
  have sz : (ipBlank cfg h n).length = 20 := by simp [ipBlank]
  have bytes : Suffix s (ipPtr s) (ipBlank cfg h n) := by
    rw [pos]
    refine ⟨input,?_⟩
    intro i len le _ _
    rw [sz] at le
    exact g.read ((show NetRange (txf+14) 20 by decide).part le)
  obtain ⟨a,pa,va,ka⟩ := ipCheck p bytes sz index init
  obtain ⟨b,pb,vb,kb⟩ := portLoad pa.toAt ((g.same pa.mem).read (by decide))
  have path := pa.join pb
  have gb := g.same path.mem
  obtain ⟨c,pc,sc⟩ := putIp pb.toAt (gb.write (by decide))
  have sc' := sc.toPutBlock
  rw [kb 7 (by decide),va] at sc'
  have header : Resident c.external (txf+14) (ip cfg h n) := by
    unfold ip
    exact insertChecksum (pseudo := []) (part := ipStart h n) (rest := addresses cfg)
      (by rw [path.mem]; exact input) (by rw [ip_start_len]; rfl)
      (by rw [ip_start_len,addr_len]; decide) sc'
  obtain ⟨t,pt,st⟩ := putPort pc ((gb.keep sc.change).write (by decide))
  have value := st.toPutBlock
  rw [sc.regs,vb,pa.mem,port] at value
  have final : Resident t.external (txf+34) (be16 h.port.toNat) := by
    rw [← storeNetwork]
    apply value.bytes (by decide) rfl
    intro i hi
    have cases : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    rcases cases with rfl | rfl <;> rfl
  refine ⟨t,pt,path.walk.join (.cons sc.cert (.one st.cert)),?_,?_,
    st.change.resident header (by rw [ip_len]; decide) (by decide),final⟩
  · intro j free
    have ok : ∀ r : Reg, r ∉ ([7,1,8] : List Reg) → r ∉ ([1] : List Reg) := by decide
    rw [st.regs,sc.regs,kb j (ok j free),ka j free]
  · exact (Binary.Change.still path.mem).then
      ((sc.change.expand (Nat.le_refl _) (by decide)).then (st.change.expand (by decide) (by decide)))

theorem buildIp [Separate σ] (p : At s 0x494) (g : GlobalAccess s) (space : TxSpace s)
    (route : SendRoute s cfg) (stamp : StampAt s h)
    (size : gpr s 12 = BitVec.ofNat 64 n) (fits : n ≤ 1480) (buffer : gpr s 15 = txf)
    (macs : Resident s.external txf (mac cfg.nextHopMac ++ mac cfg.nicMac)) :
    ∃ t, At t 0x563 ∧ CertWalk s t ∧ Keep s t [0,1,6,7,8,9,10] ∧
      Binary.Change s t (txf+12).toNat (txf+36).toNat ∧ AddressRegs t cfg ∧
      Resident t.external txf (link cfg h n) ∧
      Resident t.external (txf+34) (be16 h.port.toNat) := by
  obtain ⟨a,pa,wa,addr,zero,idx,ka⟩ := ipFields p space (g.read (by decide))
    (g.read (by decide)) (g.read (by decide)) route stamp size fits
  have da : Binary.Change s a (txf+12).toNat (txf+34).toNat := by
    have d := wa.delta
    rw [List.length_append,show (ipBlank cfg h n).length = 20 by simp [ipBlank]] at d
    exact d
  have la : memLoad a.external localPort 16 = h.port.toBitVec :=
    (loadBefore da _ _ (by decide) (by decide)).trans stamp.port
  obtain ⟨t,pt,wt,kt,dt,ipBytes,port⟩ := ipFinal (cfg := cfg) (h := h) (n := n)
    pa (g.keep da) wa.data.tail idx zero ((ka 15 (by decide)).trans buffer) la
  have netType : Resident t.external (txf+12) [8,0] :=
    dt.resident wa.data.head (by decide) (by decide)
  have d : Binary.Change s t (txf+12).toNat (txf+36).toNat :=
    (da.expand (Nat.le_refl _) (by decide)).then (dt.expand (by decide) (Nat.le_refl _))
  have keepMac := d.resident macs (by change txf.toNat + 12 ≤ _; decide) (by decide)
  refine ⟨t,pt,wa.path.join wt,?_,d,⟨?_,?_,?_,?_⟩,?_,port⟩
  · intro j free
    have ok : ∀ i : Reg, i ∉ ([0,1,6,7,8,9,10] : List Reg) → i ∉ ([7,1,8] : List Reg) := by decide
    rw [kt j (ok j free),ka j free]
  · unfold dword; rw [kt 9 (by decide)]; exact addr.src
  · unfold dword; rw [kt 10 (by decide)]; exact addr.dst
  · unfold dword; rw [kt 0 (by decide)]; exact addr.hiSrc
  · unfold dword; rw [kt 6 (by decide)]; exact addr.hiDst
  · unfold link JobChannel.Network.TCP.ethernet
    exact (keepMac.append netType).append ipBytes

end JobChannel.HTTPS.Agent.ServiceElf.Transport
