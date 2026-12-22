import Harness.Proofs.ServiceHttpTransmit
import Harness.Proofs.ServiceSecureDisclosure

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Delta Point MbedTlsContract SendTrace verifiedAddr
  Disclosure externalBytes)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {key body xs : Bytes}
    {i n : Nat} {ra : Word} {env : Environment σ} {ok first last : Bool}
    {es fs : List (Secure.Event σ)} {d : Disclosure σ}

inductive Requests (key body : Bytes) : List (Secure.Event σ) → Bool → Bool → Prop
  | stopped {es : List (Secure.Event σ)} {n : Nat}
      (attempt : SendTrace (header key body.length) es n false) :
      Requests key body es false false
  | sent {es fs : List (Secure.Event σ)} {n m : Nat} {ok : Bool}
      (head : SendTrace (header key body.length) es n true)
      (tail : SendTrace body fs m ok) :
      Requests key body (es ++ fs) true ok

structure Dispatch (env : Environment σ) (root s t : X86.State σ)
    (ra : Word) (key body : Bytes) (first last : Bool) : Prop where
  trace : ∃ es, Mixed env s t es ∧ Requests key body es first last ∧
    (es ≠ [] → memLoad s.external verifiedAddr 8 = 1)
  delta : Delta s t ((stackPtr s).toNat + 1448)
  flags : Secure.SameFlags s t
  sp : stackPtr t = stackPtr s
  keyCopy : ∃ a u, SendingHeader s a u key body.length
  result : if first && last then AfterSend root t ra 0x1bca body ∧ dword t 0 ≠ 0
    else PostFrame root t ra 0x1b5f ∧ gpr t 3 = 0

omit [PhysicalMemory σ] [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem externalAppend (observe : Secure.Foreign → X86.State σ → X86.State σ → Bytes)
    (es fs : List (Secure.Event σ)) :
    externalBytes observe (es ++ fs) = externalBytes observe es ++ externalBytes observe fs := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp only [List.cons_append,externalBytes,ih,List.append_assoc]

theorem AfterSend.failure (q : AfterSend root s ra i body) (site : i = 0x1bbb ∨ i = 0x1bca)
    (no : dword s 0 = 0) :
    ∃ t, Path s t 0x1b5f ∧ PostFrame root t ra 0x1b5f ∧ gpr t 3 = 0 ∧
      stackPtr t = stackPtr s := by
  have reach : ∃ t, Path s t 0x1b5f ∧ gpr t = gpr s := by
    rcases site with rfl|rfl
    · simpa only [ite_eq_left no] using headerResult (savedAt q.frame.point.toFrame)
    · simpa only [ite_eq_left no] using bodyResult (savedAt q.frame.point.toFrame)
  obtain ⟨t,path,regs⟩ := reach
  exact ⟨t,path,q.frame.read path (congrFun regs 4) (congrFun regs 5),
    (congrFun regs 3).trans q.zero,congrFun regs 4⟩

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
