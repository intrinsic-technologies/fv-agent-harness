import Harness.Proofs.ProcessToolsTrace
import Harness.Proofs.ProcessSlotTransport
import Harness.Proofs.Broker.SlotModel
import Harness.Proofs.Transfer.Execution

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ToolsTrace
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
variable {a : Window.Home} {pages : Window.Present} {s t : Virtual.Cpu a pages} {i : Nat}

theorem ordinary_bound (h : ordinaryAt i = true) : i < 0x2324 := by
  simp only [ordinaryAt,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem needed_at (h : ordinaryAt i = true) : needed (pcAt i) = liveIn i := by
  have bound := ordinary_bound h
  have pos : (pcAt i).toNat = 0x100000000+i := by
    rw [pcAt,BitVec.toNat_add,BitVec.toNat_ofNat]
    change (0x100000000+i%2^64)%2^64 = _
    rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  rw [needed,pos,Nat.add_sub_cancel_left]

theorem Step.operand (h : Step s t) (ready : ReadyToStep s) :
    ReadyToStep t ∧ ∃ i, ordinaryAt i = true ∧ s.RIP = pcAt i ∧
      CodeAt s (rawAt i) ∧ Access i s ∧ Enough (liveOut i) (needed t.RIP) := by
  obtain ⟨op,ip,enc,ok,code,access,flow⟩ := h.certified
  obtain ⟨u,run,ru,_⟩ := op.step s ready code ok
  have same := CoreTransfer.deterministic run h.next
  subst u
  have bytes : op.raw = rawAt op.off := congrArg Prod.fst enc
  have normal : true = ordinaryAt op.off := congrArg Prod.snd enc
  refine ⟨ru,op.off,normal.symm,ip,?_,access,flow⟩
  rw [← bytes]
  intro j hj
  rw [ip]
  exact (code _ (mem_codeRange _ _ j hj)).2

theorem AccessibleBytes.span {a : Window.Home} {live : Window.Present}
    {v : Virtual.Cpu a live} {addr : BitVec 64} {n : Nat}
    (access : AccessibleBytes v addr n) : Window.Span live addr.toNat n := by
  intro j hj
  let u := addr + BitVec.ofNat 64 j
  have low := access.1
  have room : memoryLimit (Virtual.Slot a live) + 2^32 ≤ 2^64 := MemoryLayout.limit_room
  have sum : u.toNat = addr.toNat + j := by
    unfold u
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [← sum]
  have mem : (PhysicalMemory.read v.external u).isSome := access.2 j hj
  cases off : (Window.view a live).vaToPa u with
  | some p => exact (Window.translates.mp off).1
  | none => simp [PhysicalMemory.read,off] at mem

end JobChannel.HTTPS.Agent.ToolsTrace
