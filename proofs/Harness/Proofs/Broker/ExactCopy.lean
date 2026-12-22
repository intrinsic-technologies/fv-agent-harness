import Harness.Proofs.Broker.CopyLoop
import Harness.Proofs.Broker.SizeValues

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {l : Part} {q : Nat}

theorem exactCopy [Separate σ] (l : Part) (f : l.code.found img)
    (p : Position img s l.first n vs) (start : gpr s 0 = l.initial)
    (src : l.source s = x) (dst : l.target s = y) (r : ByteSource s x raw)
    (len : raw.length = l.count) (w : WritableRange s y l.count)
    (below : x.toNat+raw.length ≤ y.toNat)
    (above : (stackPtr s).toNat+8*vs.length ≤ y.toNat) :
    ∃ t, LocalPath l.code s t ∧ Position img t l.doneAt n vs ∧ Keep s t [0,l.tmp] ∧
      Change s t y.toNat (y.toNat+l.count) ∧ Resident t.external y raw := by
  subst x y
  exact copyLoop l f p start r len w below above

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem copyStable (h : Keep s t [0,l.tmp]) : Stable s t := by
  intro j ok
  apply h
  intro mem
  apply ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · decide
  · cases l <;> decide

end Binary

end JobChannel.Broker.Linked
