import Harness.Proofs.ProcessTransportProtectedControl
import Harness.Proofs.ProcessTransportProtectedIp

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig} {h : Stamp} {n : Nat}

theorem buildTcpHeader [Separate σ] (p : At s 0x563) (access : GlobalAccess s)
    (room : Locals s (gpr s 5)) (route : SendRoute s cfg) (stamp : StampAt s h)
    (seq : memLoad s.external (localAt (gpr s 5) 52) 32 = BitVec.ofNat 32 h.seq)
    (header : memLoad s.external (localAt (gpr s 5) 80) 64 = twice (synMask h.flags) + 20)
    (flags : gpr s 13 = (h.flags.toBitVec.setWidth 32).setWidth 64)
    (option : gpr s 3 = synMask h.flags) (addr : AddressRegs s cfg)
    (ipBytes : Resident s.external txf (link cfg h n))
    (port : Resident s.external (txf+34) (be16 h.port.toNat)) :
    ∃ t, At t 0x61e ∧ FlatTrack 0x100060130 s t ∧ Keep s t [1,2,7] ∧
      Binary.Change s t (txf+36).toNat (bodyPtr h).toNat ∧ AddressRegs t cfg ∧
      Resident t.external txf (link cfg h n) ∧ Resident t.external (txf+34) (emptyHeader cfg h) := by
  obtain ⟨a,pa,ka,wa⟩ := writeNumbers p access room route stamp seq flags
  have da : Binary.Change s a (txf+36).toNat (txf+46).toNat := by
    have d := wa.delta
    rw [show (numberFields cfg h).length = 10 by rfl] at d
    exact d
  have ea := ka 5 (by decide)
  have fa := (ka 13 (by decide)).trans flags
  have ra : Locals a (gpr a 5) := by rw [ea]; exact room.move da
  have ha : memLoad a.external (localAt (gpr a 5) 80) 64 = twice (synMask h.flags) + 20 := by
    rw [ea]
    have bound := room.addr (off := 80) (by decide)
    have low := room.low
    have small := (gpr s 5).isLt
    have : (txf+46).toNat ≤ Binary.floor := by decide
    exact (Http.Cpu.loadAbove da (localAt (gpr s 5) 80) 64 (by omega) (by omega)).trans header
  obtain ⟨t,pt,kt,wt⟩ := writeControls pa (access.keep da) ra
    (stamp.keep da (by decide) (by decide)) ha fa ((ka 3 (by decide)).trans option)
  have both := wa.append wt (by change (txf+46).toNat = (txf+36).toNat + 10; decide)
  have delta : Binary.Change s t (txf+36).toNat (bodyPtr h).toNat := by
    have e : (txf+36).toNat + (numberFields cfg h ++ controlFields h).length =
        (bodyPtr h).toNat := by
      have control : (controlFields h).length = 8 + h.options.length := by
        rw [controlFields,List.length_append]
        rfl
      rw [bodyPtr_eq,List.length_append,show (numberFields cfg h).length = 10 by rfl,control]
      have : (txf+36).toNat = txf.toNat + 36 := rfl
      omega
    rw [← e]
    exact both.delta
  have k : Keep s t [1,2,7] := by
    intro j free
    have ok : ∀ i : Reg, i ∉ ([1,2,7] : List Reg) → i ∉ ([1,7] : List Reg) := by decide
    rw [kt j (ok j free),ka j free]
  refine ⟨t,pt,both.safe,k,delta,⟨?_,?_,?_,?_⟩,
    delta.resident ipBytes (by rw [link_len]; decide) (by decide),?_⟩
  · unfold dword; rw [k 9 (by decide)]; exact addr.src
  · unfold dword; rw [k 10 (by decide)]; exact addr.dst
  · unfold dword; rw [k 0 (by decide)]; exact addr.hiSrc
  · unfold dword; rw [k 6 (by decide)]; exact addr.hiDst
  · have port' := delta.resident port (by change (txf+34).toNat + 2 ≤ _; decide) (by decide)
    rw [emptyHeader_eq]
    exact port'.append both.data

variable {vs : List Word} {bs : Bytes}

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
    ∃ t, Headers s t n vs cfg h bs ∧ FlatTrack 0x100060130 s t := by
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
  have path := wa.join wt
  refine ⟨t,?_,path⟩
  refine ⟨⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.next sp change bound⟩,
    CleanProtectedWalk.forgetWalk path.walk,sp,?_,change,atEnd,first,tcp⟩
  have free : ∀ r ∈ preserved, r ∉ ([1,2,7] : List Reg) ∧
      r ∉ ([0,1,6,7,8,9,10] : List Reg) := by decide
  intro r hr
  rw [kt r (free r hr).1,ka r (free r hr).2]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
