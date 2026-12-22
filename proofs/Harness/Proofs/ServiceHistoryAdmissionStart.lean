import Harness.Proofs.ServiceHistoryLeaves
import Harness.Proofs.ServiceHistoryCaps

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

theorem input (h : Work .send code s t pc) (args : Entry .send s state bs)
    (size : fits requestMax bs.length) :
    Static t.external Routine.send.input bs := by
  refine ⟨h.input args size.2,?_⟩
  change 0x100de7db0 + bs.length ≤ _
  have : bs.length ≤ 0x200000 := size.2
  omega

theorem fieldsLib (h : Work r c s t pc) (fields : Fields t.external state)
    (d : Delta t.external m (Below t n)) (narrow : n ≤ 200 := by decide) : Fields m state := by
  have room := h.room
  unfold Space at room
  exact fields.move d (by unfold Free Below; intros; omega)

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
