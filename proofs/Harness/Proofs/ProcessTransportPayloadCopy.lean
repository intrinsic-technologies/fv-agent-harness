import Harness.Proofs.ProcessTransportPayload
import Harness.Proofs.ProcessTransportCertCopy
import Harness.Proofs.ProcessTransportPacketChange

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP
local notation "Fr" => Launch.Machine.Frame

def bodyPtr (h : Stamp) : Word := txf + 54 + BitVec.ofNat 64 h.options.length

theorem bodyPtr_eq (h : Stamp) : (bodyPtr h).toNat = txf.toNat + 54 + h.options.length := by
  unfold bodyPtr Stamp.options
  cases h.syn <;> decide

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ]
    {s t : X86.State σ} {n : Nat} {vs : List Word} {bs : Bytes} {h : Stamp}

theorem payloadCopy (p : Fr s 0x627 (n+2) vs)
    (opt : DataReadable s (localAt (gpr s 5) 64) 8)
    (src : DataReadable s (localAt (gpr s 5) 72) 8)
    (options : memLoad s.external (localAt (gpr s 5) 64) 64 = BitVec.ofNat 64 h.options.length)
    (buffer : gpr s 15 = txf)
    (room : WritableRange s (bodyPtr h) bs.length)
    (data : ByteSource s (memLoad s.external (localAt (gpr s 5) 72) 64) bs)
    (small : (memLoad s.external (localAt (gpr s 5) 72) 64).toNat+bs.length ≤ txf.toNat)
    (len : gpr s 2 = BitVec.ofNat 64 bs.length) (fits : h.size bs ≤ 1480) :
    ∃ t, Fr t 0x63c (n+2) vs ∧ CertWalk s t ∧ Kept s t ∧ stackPtr t = stackPtr s ∧
      Resident t.external (bodyPtr h) bs ∧
      PacketChange s t (bodyPtr h).toNat ((bodyPtr h).toNat+bs.length)
        ((stackPtr s).toNat-16) (stackPtr s).toNat := by
  have low : Binary.floor ≤ (stackPtr s).toNat := p.bank.free.low
  have start := bodyPtr_eq h
  unfold Stamp.size at fits
  have text : Launch.Machine.textEnd ≤ (bodyPtr h).toNat :=
    Nat.le_trans (by decide : Launch.Machine.textEnd ≤ txf.toNat) (by omega)
  have bound : (bodyPtr h).toNat + bs.length + 16 ≤ Binary.floor := by
    have : txf.toNat + 1514 + 16 ≤ Binary.floor := by decide
    omega
  obtain ⟨a,pa,ka,dst,source⟩ := payloadArgs ⟨p.mapped,p.ready,p.wide,p.rip⟩ opt src
  rw [buffer,options] at dst
  change gpr a 7 = bodyPtr h at dst
  have sa : stackPtr a = stackPtr s := ka 4 (by decide)
  have qa : Fr a 0x637 (n+2) vs := ⟨pa.mapped,p.wide,pa.ready,pa.ip,p.bank.same sa pa.mem⟩
  obtain ⟨_,call⟩ := pa.toAt.call qa.bank.room 0x1f 0x63c 0xfffff9e3
    (pinned637 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep pa.toAt (op637 p.wide) ⟨pa.ip,qa.bank.room⟩
    (pinned637 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  have ma : Binary.Change s a txf.toNat (stackPtr s).toNat := .still pa.mem
  have wa : WritableRange a (gpr a 7) bs.length := by rw [dst]; exact room.move ma
  have ra : ByteSource a (gpr a 6) bs := by rw [source]; exact data.move ma small (by decide)
  obtain ⟨t,ct⟩ := certCopyCall qa call cert (by decide) (by decide) wa ra
    (by rw [dst]; exact text) (by rw [source,dst]; omega) (by rw [dst]; omega)
    ((ka 2 (by decide)).trans len)
  have delta := ct.change dst (by rw [sa]; omega)
  rw [sa] at delta
  have resident := ct.bytes
  rw [dst] at resident
  refine ⟨t,ct.frame,pa.walk.join ct.cert,?_,ct.sp.trans sa,resident,
    (PacketChange.still pa.mem).join delta⟩
  have free : ∀ j ∈ preserved, j ∉ ([0,6,7] : List Reg) := by decide
  exact fun j hj => (ct.kept j hj).trans (ka j (free j hj))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
