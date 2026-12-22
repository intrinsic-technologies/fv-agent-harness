import Harness.Proofs.ServiceHistoryAdmissionStart
import Harness.Proofs.ServiceHistoryCopy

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

def success (h : History.State) (proj body : Bytes) : History.State × Bytes :=
  (⟨.awaiting,h.turns+1,proj,body,h.seen⟩,body ++ providerEnd)

def publish (h : History.State) (proj body : Bytes) : History.State × Bytes :=
  if (body ++ providerEnd).length ≤ 4*replyMax then success h proj body else close h

omit [Bindings] in
theorem checkSplit (h : History.State) (bs : Bytes) (valid : fits requestMax bs.length ∧ Harness.text bs = true) :
    check h bs = match splitQuery h bs with
      | some (proj,body) => publish h proj body
      | none => close h := by
  rw [check,ite_eq_left valid]
  rfl

structure Plan (m : σ) (state : History.State) (proj body : Bytes) : Prop where
  seen : Seen m state.seen
  count : memLoad m 0x1003666a0 32 = word32 proj.length
  small : proj.length ≤ 0x200000
  hist : HistoryBytes m body

theorem Plan.move (h : Plan m state proj body) (d : Delta m m' P)
    (projLen : Free P 0x1003666a0 0x1003666a4)
    (bytes : Free P 0x100466730 (0x100466740 + body.length))
    (names : Free P 0x100866740 0x1008a7744) : Plan m' state proj body :=
  ⟨h.seen.move d names,(d.load 0x1003666a0 32 (by decide) projLen).trans h.count,
    h.small,h.hist.move d bytes⟩

theorem Plan.stack (h : Plan m state proj body) (d : Delta m m' (Below t n))
    (sp : Space t n) : Plan m' state proj body := by
  have := h.hist.small
  unfold Space at sp
  apply h.move d <;> unfold Free Below <;> intros <;> omega

theorem Plan.ready (h : Plan m state proj body)
    (projData : Resident m projectPtr proj) (d : Delta m m' P)
    (other : Free P 0x100166698 0x1008a7744)
    (mode : memLoad m' statePtr 32 = 1) :
    Rep m' (success state proj body).1 := by
  have old : Projection m proj := ⟨h.count,h.small,projData⟩
  have lim := h.hist.small
  refine ⟨mode,fun _ _ => ⟨old.move d (other.part (by decide) (by decide)),
    h.hist.move d (other.part (by decide) (by omega)),h.seen.move d (other.part (by decide) (by decide)),
    ?_,?_⟩⟩
  · intro items bad; cases bad
  intro bad; cases bad

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
