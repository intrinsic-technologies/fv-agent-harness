import Harness.Proofs.ServiceObservableLibWrite

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
open ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Spec.Headline (mbedCode transportOwned transportStateStart transportDataEnd)
open ToolsArgs (libSpill Returned writePrefix)
open ServiceElf.Secure.Setup (prefixChange prefixData)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {s t : Slot.CPU} {bs : Bytes} {i : Nat} {ra : Word} {c : Region}

structure WriteEffect (s t : Slot.CPU) (bs : Bytes) : Prop where
  walk : CertWalk s t
  saved : Kept s t
  ready : ReadyToStep t
  ip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  value : gpr t 0 = gpr s 7
  bytes : Resident t.external (gpr s 7) bs
  delta : ∃ a : Slot.CPU, Binary.Change s a ((stackPtr s).toNat-8) (stackPtr s).toNat ∧
    Binary.Change a t (gpr s 7).toNat ((gpr s 7).toNat+bs.length)

theorem WriteEffect.same (h : WriteEffect s t bs)
    (high : deadlineAddr.toNat + 8 ≤ (stackPtr s).toNat)
    (dst : deadlineAddr.toNat ≤ (gpr s 7).toNat) : SameTransport s t := by
  obtain ⟨a,d,e⟩ := h.delta
  intro x inside
  have below : x.toNat < deadlineAddr.toNat := by
    rcases inside with lower | upper
    · exact Nat.lt_of_lt_of_le lower.2 (by decide)
    · exact upper.2
  exact (e.other x (.inl (by omega))).trans (d.other x (.inl (by omega)))

theorem writeEffect (p : Fr s i 1 [ra]) (room : WritableRange s (gpr s 7) bs.length)
    (ret : Returned c s t (writePrefix s bs bs.length) (gpr s 7)) (walk : CertWalk s t) :
    WriteEffect s t bs := by
  let a : Slot.CPU := {s with external := libSpill s}
  have m : a.external = libSpill s := rfl
  have ch := copySpill p m
  have after := prefixChange room m ret.mem (Nat.le_refl _)
  have data : Resident t.external (gpr s 7) bs :=
    fun k lt => prefixData room m ch (Nat.le_refl _) ret.mem k lt lt
  exact ⟨walk,ret.saved,ret.ready,ret.rip,ret.sp,ret.value,data,a,ch,after⟩

theorem memcpy (p : Fr s 0x1f 1 [ra]) (caller : mbedCode ra)
    (range : WriteRange s bs) (data : ByteSource s (gpr s 6) bs)
    (len : (gpr s 2).toNat = bs.length)
    (spill : (gpr s 6).toNat + bs.length ≤ (stackPtr s).toNat-8 ∨
        (stackPtr s).toNat ≤ (gpr s 6).toNat)
    (apart : (gpr s 6).toNat + bs.length ≤ (gpr s 7).toNat ∨
        (gpr s 7).toNat + bs.length ≤ (gpr s 6).toNat)
    (bound : (gpr s 6).toNat + bs.length ≤ 2^64) :
    ∃ t, WriteEffect s t bs := by
  obtain ⟨limit,safe,_⟩ := libraryReturn caller
  have l := writeLayout Ulib.memcpyFound p limit range
  have input := copySource p range.writable data ⟨spill,apart,bound⟩
  have count : gpr s 2 = BitVec.ofNat 64 bs.length := by rw [← len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨t,ret,walk⟩ := certMemcpyRet (p.site Ulib.memcpyFound) l input count
    (by rw [← len]; exact (gpr s 2).isLt) (by rw [p.bank.top]; exact safe)
  exact ⟨t,writeEffect p range.writable ret walk⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
