import Harness.Proofs.ServiceDecodeDocEntry
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

theorem Scan.keep (p : Scan s t j xs) (args : ReplyArgs s)
    (diff : Changed t.external u.external P)
    (off : ∀ i, (0x100fe7db0 ≤ i ∧ i < 0x1013e7db0) ∨ Moved s i → ¬ P i)
    (same : gpr u = gpr t) : Scan s u j xs := by
  have := p.fit
  have := rawAt_nat (i := j) (by omega)
  have := args.localNat 88 (by decide)
  have := args.room.2
  refine ⟨p.fit,diff.bytes p.src (by omega) (fun i lo hi => off i (.inl (by omega))),
    by rw [same,p.here],by rw [same,p.last],?_⟩
  exact (diff.load _ _ (by unfold pos; omega) (fun i lo hi => off i (.inr ⟨lo,hi⟩))).trans p.ptr

omit [Bindings] in
theorem cursorDiff (j : Nat) :
    (rawAt j).setWidth 32 - rawBase.setWidth 32 = BitVec.ofNat 32 j := by
  rw [rawAt,bump,BitVec.setWidth_add _ _ (by decide),u32_narrow,BitVec.add_comm,
    BitVec.add_sub_cancel]

namespace Atom

variable {d : Nat}

structure Start (s t : X86.State σ) (n i j d : Nat) (xs : Bytes) : Prop
    extends Core s t 0x3335 n j xs where
  fixed : Fixed s t.external n
  row : memLoad t.external (frameAt s 48) 64 = BitVec.ofNat 64 i
  dep : memLoad t.external (frameAt s 72) 64 = BitVec.ofNat 64 d
  more : d < 64
  low : 0 < i
  high : i ≤ 65536

variable [Separate σ]

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
