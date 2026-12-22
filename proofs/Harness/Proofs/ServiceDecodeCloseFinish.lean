import Harness.Proofs.ServiceDecodeCloseFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP)
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a n d pc next kind : Nat} {x : Word}
  {xs ys : Bytes} {b : UInt8} {P Q : Nat → Prop} {c : Region}

omit [Bindings] in
theorem offset (le : j ≤ 4194304) :
    (rawAt j).setWidth 32 - rawBase.setWidth 32 = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,BitVec.toNat_setWidth,show rawBase.toNat = 0x100fe7db0 by rfl,
    BitVec.toNat_setWidth,rawAt_nat le,BitVec.toNat_ofNat]
  omega

theorem linked {m'' : σ} (hi : a ≤ 65536)
    (d₁ : Changed m m' (SpanAt (cell a 4) 4)) (old : field32 m' (cell a 4) (i+1))
    (d₂ : Changed m' m'' (SpanAt (cell a 16) 4)) (new : field32 m'' (cell a 16) j) :
    Changed m m'' (WriteRow a) ∧ Link m'' a (i+1) j := by
  have := cell_nat (k := 4) hi (by decide)
  have := cell_nat (k := 16) hi (by decide)
  refine ⟨(d₁.widen (fun _ h => .inl h)).trans (d₂.widen (fun _ h => .inr h)),?_,new⟩
  rw [field32,d₂.load _ _ (by omega) (by unfold SpanAt; intros; omega)]
  exact old

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [PhysicalMemory σ] in
theorem rowRange (s : X86.State σ) (lo : 0 < a) (hi : a ≤ 65536) :
    ∀ k, WriteRow a k → Range s k := by
  intro k h
  exact h.elim (fieldRange lo hi (by decide : 4 ≤ 16) s k)
    (fieldRange lo hi (by decide : 16 ≤ 16) s k)

variable [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
