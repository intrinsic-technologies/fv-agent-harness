import Harness.Proofs.ProcessTransportEntry
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s : X86.State σ} {bp : Word} {n : Nat} {vs : List Word}

private theorem slotWord (free : Lower s bp 10) (k : Nat) (lt : k < 10) :
    DataWritable s (localAt bp (8*(k+1))) 8 ∧ DataReadable s (localAt bp (8*(k+1))) 8 := by
  obtain ⟨x,h,depth⟩ := Lower.reserve (i := k) (n := 1) (free.fewer (by omega))
  have space : Binary.floor + 8 ≤ x.toNat := h.1
  have nat : (BitVec.ofNat 64 (8*(k+1))).toNat = 8*(k+1) := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq : localAt bp (8*(k+1)) = x - 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [localAt,← BitVec.sub_eq_add_neg,
      BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8*(k+1))).toNat ≤ bp.toNat; omega),
      BitVec.toNat_sub_of_le (by change 8 ≤ x.toNat; omega),nat]
    change bp.toNat - 8*(k+1) = x.toNat - 8
    omega
  rw [eq]
  exact ⟨h.2.1,h.2.2.1⟩

theorem frameLocals (p : Fr s 0x3f4 (n+19) vs) (g : GlobalAccess s) :
    Locals s (stackPtr s - 8) := by
  let bp := stackPtr s - 8
  have free : Lower s bp 10 := Lower.fewer (n := n+18) p.bank.free.2.2.2 (by omega)
  obtain ⟨x,h,d⟩ := Lower.reserve (i := 10) (n := 0) free
  have low := h.low
  refine ⟨by change Binary.floor + 80 ≤ bp.toNat; omega,?_⟩
  intro off width slot _ _
  rcases slot with ⟨rfl,rfl⟩|⟨whereAt,rfl⟩
  · have w : DataWritable s (localAt bp 56) 8 := (slotWord free 6 (by decide)).1
    have eq : bump (localAt bp 56) 4 = localAt bp 52 := by
      rw [bump,localAt,localAt,BitVec.add_assoc]; rfl
    have half := g.part (i := 4) (k := 4) w (by decide)
    rw [eq] at half
    exact ⟨half.2,half.1⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at whereAt
    rcases whereAt with rfl|rfl|rfl|rfl
    · exact slotWord free 5 (by decide)
    · exact slotWord free 7 (by decide)
    · exact slotWord free 8 (by decide)
    · exact slotWord free 9 (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
