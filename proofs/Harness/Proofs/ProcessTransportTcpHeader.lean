import Harness.Proofs.ProcessTransportFields
import Harness.Proofs.ProcessTransportPayloadCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

def emptyHeader (cfg : FilterConfig) (h : Stamp) :=
  tcpStart cfg h ++ [0,0] ++ tcpEnd h []

theorem emptyHeader_eq (cfg : FilterConfig) (h : Stamp) :
    emptyHeader cfg h = be16 h.port.toNat ++ (numberFields cfg h ++ controlFields h) := by
  simp only [emptyHeader,tcpStart,tcpEnd,numberFields,controlFields,List.append_assoc,
    List.append_nil,List.cons_append,List.nil_append]

@[simp] theorem emptyHeader_len (cfg : FilterConfig) (h : Stamp) :
    (emptyHeader cfg h).length = 20 + h.options.length := by
  simp [emptyHeader] <;> omega

theorem bodyAfter (cfg : FilterConfig) (h : Stamp) :
    bump (txf+34) (emptyHeader cfg h).length = bodyPtr h := by
  rw [emptyHeader_len,bump_add,bodyPtr]
  rfl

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
    ∃ t, At t 0x61e ∧ CertWalk s t ∧ Keep s t [1,2,7] ∧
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
  refine ⟨t,pt,both.path,k,delta,⟨?_,?_,?_,?_⟩,
    delta.resident ipBytes (by rw [link_len]; decide) (by decide),?_⟩
  · unfold dword; rw [k 9 (by decide)]; exact addr.src
  · unfold dword; rw [k 10 (by decide)]; exact addr.dst
  · unfold dword; rw [k 0 (by decide)]; exact addr.hiSrc
  · unfold dword; rw [k 6 (by decide)]; exact addr.hiDst
  · have port' := delta.resident port (by change (txf+34).toNat + 2 ≤ _; decide) (by decide)
    rw [emptyHeader_eq]
    exact port'.append both.data

end JobChannel.HTTPS.Agent.ServiceElf.Transport
