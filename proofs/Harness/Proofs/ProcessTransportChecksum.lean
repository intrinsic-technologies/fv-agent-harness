import Harness.Proofs.ProcessTransportIpSum
import Harness.Proofs.ProcessTransportTcpSum
import Harness.Proofs.ProcessTransportFold
import Harness.Proofs.SpecSupport.Network.TCP.Checksum
import Harness.Proofs.Broker.PutBlock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

open JobChannel.Network.Fixture

def checksumReg (bs : Bytes) : BitVec 16 :=
  (csumFold (total bs).toUInt32).toBitVec.rotateLeft 8

theorem tcpCheck {pseudo bs : Bytes} (p : At s 0x678)
    (input : TcpInput s bs) (len : 2 ≤ bs.length)
    (even : pseudo.length % 2 = 0)
    (acc : dword s 0 = BitVec.ofNat 32 (total pseudo)) :
    ∃ t, CertPath s t 0x6c6 ∧
      (gpr t 0).setWidth 16 = checksumReg (pseudo ++ bs) ∧ Keep s t [0,1,2,6] := by
  obtain ⟨a,pa,va,ka⟩ := tcpSum p input len
  have raw : (dword a 0).toNat = (total (pseudo ++ bs)).toUInt32.toNat := by
    rw [va,acc,total_append _ _ even,← BitVec.ofNat_add]
    rfl
  obtain ⟨t,pt,vt,kt⟩ := tcpFold pa.toAt _ raw
  refine ⟨t,pa.join pt,vt,?_⟩
  intro j free
  have prop : ∀ r : Reg, r ∉ ([0,1,2,6] : List Reg) →
      r ∉ ([0,1,2] : List Reg) ∧ r ∉ ([0,1,6] : List Reg) := by decide
  exact (kt j (prop j free).1).trans (ka j (prop j free).2)

theorem ipCheck {bs : Bytes} (p : At s 0x50e) (input : Suffix s (ipPtr s) bs)
    (len : bs.length = 20) (index : gpr s 8 = -2) (init : dword s 7 = 0) :
    ∃ t, CertPath s t 0x54a ∧
      (gpr t 7).setWidth 16 = checksumReg bs ∧ Keep s t [7,1,8] := by
  obtain ⟨a,pa,va,ka⟩ := ipSum p input len index init
  have raw : (dword a 7).toNat = (total bs).toUInt32.toNat := by rw [va]; rfl
  obtain ⟨t,pt,vt,kt⟩ := ipFold pa.toAt _ raw
  exact ⟨t,pa.join pt,vt,fun j free => (kt j free).trans (ka j free)⟩

omit [Bindings] in
private theorem octets (x : BitVec 16) :
    ((x.rotateLeft 8).setWidth 8 = (x >>> 8).setWidth 8) ∧
    (((x.rotateLeft 8) >>> 8).setWidth 8 = x.setWidth 8) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_rotateLeft,BitVec.getLsbD_ushiftRight,hi,show 8+i < 16 by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi,show i < 16 by omega,show 8+i < 16 by omega,show ¬8+i < 8 by omega]

omit [Bindings] in
theorem storeNetwork (v : UInt16) :
    [storedByte (v.toBitVec.rotateLeft 8) 0,storedByte (v.toBitVec.rotateLeft 8) 1] =
      be16 v.toNat := by
  have first := congrArg BitVec.toNat (octets v.toBitVec).1
  have second := congrArg BitVec.toNat (octets v.toBitVec).2
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,UInt16.toNat_toBitVec,
    Nat.shiftRight_eq_div_pow] at first second
  unfold be16 storedByte
  congr 1
  · apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8,UInt8.toNat_ofNat',Nat.shiftRight_eq_div_pow]
    simpa using first
  · congr 1
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8,UInt8.toNat_ofNat',Nat.shiftRight_eq_div_pow]
    exact second

theorem checksumBytes {x : Word} {bs : Bytes} {j : Nat}
    (w : PutBlock s t j x (checksumReg bs)) :
    Resident t.external x (checksum bs) := by
  rw [computed,← storeNetwork]
  apply w.bytes (by decide) rfl
  intro i hi
  have k : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
  rcases k with rfl|rfl <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
