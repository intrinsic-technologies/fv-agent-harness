import Harness.Proofs.ServiceDecodeDocPost
import Harness.Proofs.ServiceDecodeAtomQuotedCall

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

namespace Atom

variable {d : Nat}

theorem stringData (p : Tagged s t u n i 3 (ws tail))
    (high : i ≤ 65536) (len : k + tail.length = n)
    (size : j + 1 + bs.length < k) (slot : field32 t.external (cell i 12) (j+1))
    (src : CText t.external (tokenAt j) bs) :
    DataAt u.external i j (n-(ws tail).length) 3 (some bs) := by
  have := p.args.depth
  have := p.args.localNat 88 (by decide)
  have := cell_nat (k := 0) high (by decide)
  have := cell_nat (k := 12) high (by decide)
  have := ws_len tail
  have := src.lo
  have := src.hi
  have endSize : (bs ++ [0]).length = bs.length + 1 := by simp
  refine ⟨p.tag,fun h => (h rfl).elim,?_⟩
  intro ys same
  cases same
  exact ⟨by omega,
    (p.diff.load _ _ (by omega) (by unfold TagWrite Moved pos SpanAt; intros; omega)).trans slot,
    src.lo,src.hi,src.clean,p.diff.bytes src.bytes (by omega)
      (by unfold TagWrite Moved pos SpanAt; intros; omega)⟩

variable [Separate σ] [StackModel σ]

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
