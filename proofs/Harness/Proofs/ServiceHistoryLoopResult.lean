import Harness.Proofs.ServiceHistoryAction

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {items todo : List Item} {it : Item} {rec_ : Record}

def remaining (state : History.State) (proj body : Bytes) (todo : List Item) (xs : Bytes) :=
  match matchAll todo xs with
  | none => close state
  | some (rs,last) => suffixResult state (proj ++ rs.flatMap Record.json)
      (body ++ rs.flatMap addition) last

section
omit [Bindings]

theorem nilRemaining : remaining state proj body [] xs = suffixResult state proj body xs := by
  simp only [remaining,matchAll,List.flatMap_nil,List.append_nil]

theorem badRemaining (no : matchOne it xs = none) :
    remaining state proj body (it::todo) xs = close state := by
  rw [remaining,matchAll,no]; rfl

theorem nextRemaining (ok : matchOne it xs = some (rec_,tail)) :
    remaining state proj body (it::todo) xs =
    remaining state (proj ++ rec_.json) (body ++ addition rec_) todo tail := by
  rw [remaining,remaining,matchAll,ok]
  cases e : matchAll todo tail <;> simp only [Bind.bind,Option.bind,e,Pure.pure,
    List.flatMap_cons,List.append_assoc] <;> rfl

theorem overflow (later : state.mode ≠ .first) (over : 0x400000 < body.length) :
    remaining state proj body todo xs = close state := by
  unfold remaining
  split
  · rfl
  rename_i rs last _
  rw [suffixResult]
  split
  · rw [nextProvider,ite_eq_right later,publish,ite_eq_right]
    change ¬ _ ≤ 0x400000
    rw [List.length_append,List.length_append]
    omega
  rfl

theorem projectedCheck (mode : state.mode = .next items)
    (valid : fits requestMax bs.length ∧ Harness.text bs = true)
    (ok : eat bs state.projection = some xs) :
    check state bs = remaining state state.projection state.provider items xs := by
  have later : state.mode ≠ .first := by rw [mode]; intro e; cases e
  rw [checkSplit _ _ valid,splitQuery,mode,remaining]
  cases e : matchAll items xs with
  | none => simp only [ok,Bind.bind,Option.bind,e]
  | some pair =>
    obtain ⟨rs,last⟩ := pair
    by_cases good : last = controllerEnd
    · simp only [ok,Bind.bind,Option.bind,e,guard,good,ite_true,suffixResult,nextProvider,ite_eq_right later]
      rfl
    simp only [ok,Bind.bind,Option.bind,e,guard,ite_eq_right good,suffixResult]
    rfl

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
