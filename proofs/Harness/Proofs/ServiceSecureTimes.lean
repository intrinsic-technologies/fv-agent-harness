import Harness.Proofs.ServiceSecureOpening
import Harness.Proofs.ServiceSecureWall
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

namespace Setup
variable [Separate σ] {x : Word}

omit [Separate σ] in
theorem State.recordTime (p : State s i) (q : Point t j 8 []) (regs : gpr t = gpr s)
    (ch : Binary.Change s t x.toNat (x.toNat+8)) (site : x = deadlineAddr ∨ x = finishByAddr) :
    State t j ∧ StartDelta s t (stackPtr s).toNat ∧ SameFlags s t := by
  have top := p.top
  have l : dataStart ≤ x.toNat := by rcases site with rfl|rfl <;> decide
  have h : x.toNat + 8 ≤ globalEnd := by rcases site with rfl|rfl <;> decide
  have d : StartDelta s t (stackPtr s).toNat := by
    refine ⟨ch.expand l (by omega),?_,?_,?_⟩
    all_goals
      intro b lo hi
      apply ch.other
      rcases site with rfl|rfl <;>
        simp only [show deadlineAddr.toNat = 0x100060118 by rfl,
          show finishByAddr.toNat = 0x100060120 by rfl] <;> omega
  have sp : stackPtr t = stackPtr s := congrFun regs 4
  refine ⟨⟨q,p.access.next d,by rw [regs,p.bx],by rw [regs,p.mac],by rw [regs,sp,p.bp],
    ?_,?_,?_,?_,by rw [sp]; exact p.fit⟩,d,?_⟩
  · rw [sp]; exact p.room.move ch
  · rw [sp]; exact ch.write p.one
  · rw [sp]; exact ch.write p.two
  · rw [sp]; exact ch.write p.three
  · intro b flag
    apply ch.other
    rcases flag with rfl|rfl|rfl <;> rcases site with rfl|rfl <;> decide

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure
