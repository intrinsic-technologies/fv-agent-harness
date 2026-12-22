import Harness.Proofs.ServiceHistoryDeliveryLength

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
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

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes} {items : List Item} {fresh : List Bytes}
variable {acc todo : List Item} {it : Item} {call : Call} {ch : UInt8}

def Finishing (s : X86.State σ) (i j : Nat) :=
  ((stackPtr s).toNat - 120 ≤ j ∧ j < (stackPtr s).toNat - 104) ∨
  (0x1004666b0 + 16*i + 8 ≤ j ∧ j < 0x1004666b0 + 16*i + 16)

variable [Separate σ]

theorem PayloadFrame.move (h : PayloadFrame s m state raw pair items acc it todo fresh)
    (d : Delta m m' (Finishing s acc.length)) (sp : Space s 2304) :
    PayloadFrame s m' state raw pair items acc it todo fresh := by
  have depthOK := sp
  unfold Space at depthOK
  have i := h.item.index
  have pos := actionAddr acc.length i
  have sz := h.seen.small
  have change : Delta m m' (Iteration s acc.length fresh.length) :=
    d.widen (by unfold Iteration Finishing; intros; omega)
  exact ⟨h.fixed.move change sp,h.parts,h.seen.move d (by unfold Free Finishing; intros; omega),
    h.previous.move change sp (Nat.le_refl _) sz,
    h.count.move d sp (by unfold Free Finishing; intros; omega),
    h.index.move d sp (by unfold Free Finishing; intros; omega),
    h.link.move d (by unfold Free Finishing; intros; omega)
      (by unfold Free Finishing; intros; omega) (Nat.le_refl _)⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
