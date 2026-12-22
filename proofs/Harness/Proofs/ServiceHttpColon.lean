import Harness.Proofs.ServiceHttpNameLoop
import Harness.Proofs.ServiceSecureTimeCheck

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd editEffect)

def trimField (tail : Bytes) := ((tail.dropWhile space).reverse.dropWhile space).reverse

theorem colonParts (xs : Bytes) :
    (58 ∉ xs ∧ splitField xs = none) ∨
    ∃ pre tail : Bytes, xs = pre ++ 58 :: tail ∧ 58 ∈ xs ∧ xs.idxOf 58 = pre.length ∧
      splitField xs = if pre.isEmpty || !pre.all nameChar then none else some (pre,trimField tail) := by
  suffices (58 ∉ xs ∧ xs.dropWhile (· != 58) = []) ∨
      ∃ pre tail : Bytes, xs = pre ++ 58 :: tail ∧ 58 ∈ xs ∧ xs.idxOf 58 = pre.length ∧
        xs.takeWhile (· != 58) = pre ∧ xs.dropWhile (· != 58) = 58 :: tail by
    rcases this with ⟨no,e⟩|⟨pre,tail,eq,m,idx,t,d⟩
    · exact .inl ⟨no,by simp only [splitField,e]⟩
    · exact .inr ⟨pre,tail,eq,m,idx,by simp only [splitField,t,d,trimField]⟩
  induction xs with
  | nil => exact .inl ⟨by simp,rfl⟩
  | cons c xs ih =>
    by_cases eq : c = 58
    · subst c
      exact .inr ⟨[],xs,rfl,by simp,by simp,rfl,rfl⟩
    rcases ih with ⟨no,d⟩|⟨pre,tail,e,m,idx,t,d⟩
    · exact .inl ⟨by simp [Ne.symm eq,no],by simp [eq,d]⟩
    · refine .inr ⟨c::pre,tail,by rw [e]; rfl,List.mem_cons_of_mem c m,?_,?_,?_⟩
      · simp [List.idxOf_cons,eq,idx]
      · simp [eq,t]
      · simp [eq,d]

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : UInt8} {xs ys : Bytes} {i k : Nat}

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
