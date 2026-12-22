import Harness.Proofs.ProcessTransportRoom
import Harness.Proofs.ProcessTransportTcpHeader
import Harness.Proofs.ProcessTransportTcpFinal

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig}
    {n : Nat} {vs : List Word} {h : Stamp} {bs : Bytes}

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem appendBody (head : Resident s.external (txf+34) (emptyHeader cfg h))
    (data : Resident s.external (bodyPtr h) bs) :
    Resident s.external (txf+34) (tcpBlank cfg h bs) := by
  have eq : tcpBlank cfg h bs = emptyHeader cfg h ++ bs := by
    simp only [tcpBlank,emptyHeader,tcpEnd,List.append_nil,List.append_assoc]
  rw [eq]
  apply head.append
  rw [bodyAfter]
  exact data

structure BodyAt (s t : X86.State σ) (cfg : FilterConfig) (h : Stamp) (bs : Bytes) : Prop where
  atSum : At t 0x65a
  path : CertWalk s t
  kept : Kept s t
  sp : stackPtr t = stackPtr s
  addr : AddressRegs t cfg
  length : gpr t 2 = BitVec.ofNat 64 bs.length
  data : Resident t.external (bodyPtr h) bs
  delta : PacketChange s t (bodyPtr h).toNat ((bodyPtr h).toNat+bs.length)
    ((stackPtr s).toNat-16) (stackPtr s).toNat

theorem BodyAt.segment (v : BodyAt s t cfg h bs)
    (head : Resident s.external (txf+34) (emptyHeader cfg h)) :
    Resident t.external (txf+34) (tcpBlank cfg h bs) := by
  apply appendBody _ v.data
  apply v.delta.toChange.resident head _ (Nat.le_of_lt (bodyPtr h).isLt)
  rw [emptyHeader_len,bodyPtr_eq]
  have : (txf+34).toNat = txf.toNat+34 := rfl
  omega

theorem buildPayload [StackModel σ] [Separate σ] (p : Fr s 0x61e (n+2) vs)
    (access : GlobalAccess s) (space : Locals s (gpr s 5))
    (route : SendRoute s cfg) (addr : AddressRegs s cfg)
    (buffer : gpr s 15 = txf)
    (options : memLoad s.external (localAt (gpr s 5) 64) 64 = BitVec.ofNat 64 h.options.length)
    (count : memLoad s.external (localAt (gpr s 5) 48) 64 = BitVec.ofNat 64 bs.length)
    (base : (stackPtr s).toNat + 80 = (gpr s 5).toNat)
    (fit : h.size bs ≤ 1480)
    (data : bs ≠ [] → let x := memLoad s.external (localAt (gpr s 5) 72) 64
      ByteSource s x bs ∧ x.toNat + bs.length ≤ txf.toNat) :
    ∃ t, BodyAt s t cfg h bs := by
  obtain ⟨a,pa,len,ka⟩ := payloadGuard ⟨p.mapped,p.ready,p.wide,p.rip⟩
    (space.access 48 8 (by decide) (by decide) (by decide)).2
  rw [count] at len pa
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have kept : Kept s a := by
    have free : ∀ j ∈ preserved, j ∉ ([2] : List Reg) := by decide
    exact fun j hj => ka j (free j hj)
  by_cases empty : bs = []
  · subst bs
    refine ⟨a,pa.toAt,pa.walk,kept,sa,⟨?_,?_,?_,?_⟩,len,.nil,.still pa.mem⟩
    · unfold dword; rw [ka 9 (by decide)]; exact addr.src
    · unfold dword; rw [ka 10 (by decide)]; exact addr.dst
    · unfold dword; rw [ka 0 (by decide)]; exact addr.hiSrc
    · unfold dword; rw [ka 6 (by decide)]; exact addr.hiDst
  have ne : BitVec.ofNat 64 bs.length ≠ 0 := by
    have pos : 0 < bs.length := List.length_pos_iff.mpr empty
    intro eq
    have zero := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat] at zero
    change bs.length % 2^64 = 0 at zero
    unfold Stamp.size at fit
    omega
  rw [ite_eq_right ne] at pa
  have fa : Fr a 0x627 (n+2) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sa pa.mem⟩
  have ma : Binary.Change s a txf.toNat (stackPtr s).toNat := .still pa.mem
  have la : Locals a (gpr a 5) := by rw [ka 5 (by decide)]; exact space.move ma
  have src := data empty
  have srcA : ByteSource a (memLoad a.external (localAt (gpr a 5) 72) 64) bs := by
    rw [pa.mem,ka 5 (by decide)]
    exact src.1.move ma src.2 (by decide)
  obtain ⟨b,fb,wb,kb,sb,body,db⟩ := payloadCopy (h := h) fa
    (la.access 64 8 (by decide) (by decide) (by decide)).2
    (la.access 72 8 (by decide) (by decide) (by decide)).2
    (by rw [pa.mem,ka 5 (by decide),options]) ((ka 15 (by decide)).trans buffer)
    (bodyRoom (access.same pa.mem) fit) srcA (by rw [pa.mem,ka 5 (by decide)]; exact src.2) len fit
  rw [sa] at db
  have delta := (PacketChange.still pa.mem).join db
  have bp : gpr b 5 = gpr s 5 := (kb 5 (by decide)).trans (ka 5 (by decide))
  have lb : Locals b (gpr b 5) := by rw [bp]; exact space.move delta.toChange
  have g := access.keep delta.toChange
  have lo : config.toNat + 22 ≤ (bodyPtr h).toNat := by
    rw [bodyPtr_eq]
    exact Nat.le_trans (by decide : config.toNat + 22 ≤ txf.toNat + 54) (Nat.le_add_right _ _)
  obtain ⟨t,pt,atEnd,kt,nt⟩ := reloadAddresses ⟨fb.mapped,fb.ready,fb.wide,fb.rip⟩
    (lb.access 48 8 (by decide) (by decide) (by decide)).2
    (g.read (by decide)) (g.read (by decide)) (route.keep delta.toChange lo)
  refine ⟨t,pt.toAt,pa.walk.join (wb.join pt.walk),?_,?_,atEnd,?_,by rw [pt.mem]; exact body,
    delta.join (.still pt.mem)⟩
  · have free : ∀ j ∈ preserved, j ∉ ([0,2,6,9,10] : List Reg) := by decide
    exact fun j hj => (kt j (free j hj)).trans ((kb j hj).trans (kept j hj))
  · exact (show stackPtr t = stackPtr b from kt 4 (by decide)).trans (sb.trans sa)
  · rw [nt,bp]
    have pos := space.addr (off := 48) (by decide)
    exact (delta.toChange.above (by omega) (space.access 48 8 (by decide) (by decide)
      (by decide)).2).trans count

end JobChannel.HTTPS.Agent.ServiceElf.Transport
