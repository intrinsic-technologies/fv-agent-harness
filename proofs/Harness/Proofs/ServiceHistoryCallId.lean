import Harness.Proofs.ServiceHistoryCallHead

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

variable {id : Bytes}

variable [Separate σ]

theorem viewAfterCell (h : Work .send code s t pc) (w : PutBlock t u j (slotSP s i) x)
    (v : View t.external (cur s) y xs) (valid : Slot i := by decide) :
    View u.external (cur s) y xs := by
  have pos := slotPos h i valid
  have ptr := curPos h
  have depth : Space s 320 := h.space
  have q := v.query
  have d : Delta t.external u.external (Span (slotSP s i) 8) :=
    w.mem.symm ▸ storeDelta _ t x (h.slot (slotOK h i valid))
  unfold Slot at valid
  unfold Space at depth
  exact v.move d (by unfold Span; intros; omega) (by unfold Span; intros; omega)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
