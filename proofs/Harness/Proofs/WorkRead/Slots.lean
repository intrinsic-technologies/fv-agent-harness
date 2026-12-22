import Harness.Proofs.WorkRead.Context

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness
open Harness.Spec.Headline
open ProcessResults (Resume SavedSlots destinations)

variable {r : KernelRun} {k n pc : Nat} {e : ResultIO.Event}
  {a : Tools.Action} {s t : CPU}

private theorem saved (ctx : Context a s) (res : Resume r k n e s t pc)
    (region : ∀ j, destinations s j → 0x100040350 ≤ j ∧ j < 0x100040350 + 4096) :
    SavedSlots s t := by
  refine .ofChange ctx.space (res.kept 4 (by decide) (by decide) (by decide) (by decide))
    res.frame ?_
  intro j
  have low := ctx.low
  intros
  intro written
  have hit := region j written
  omega

theorem AtOpen.slots (h : AtOpen a s) (res : Resume r k n e s t 0x1d9a) :
    SavedSlots s t := by
  refine saved h.ctx res ?_
  intro j hit
  rw [destinations,h.nr] at hit
  exact False.elim hit

theorem AtRead.slots (h : AtRead a s) (res : Resume r k n e s t 0x1e07) :
    SavedSlots s t :=
  WorkRead.saved h.ctx res (readSpan h.nr h.dest h.size)

theorem AtClose.slots (h : AtClose a s pc) (res : Resume r k n e s t pc) :
    SavedSlots s t := by
  refine saved h.ctx res ?_
  intro j hit
  rw [destinations,h.nr] at hit
  exact False.elim hit

end JobChannel.HTTPS.Agent.WorkRead
