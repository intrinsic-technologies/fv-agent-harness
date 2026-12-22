import Harness.Proofs.ServiceDecodeDocTag
import Harness.Proofs.ServiceDecodeNumber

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

variable {kind d : Nat}

theorem numericCursor (p : Core s t pc n j xs) (small : i ≤ 65536)
    (bound : l ≤ xs.length) (r : Number.Finish s t u i (j+l) kind) :
    Scan s u (j+l) (xs.drop l) := by
  have fit := p.cursor.fit
  have len : j+l+(xs.drop l).length = j+xs.length := by rw [List.length_drop]; omega
  have src : Resident t.external (rawAt (j+l)) (xs.drop l) := by
    rw [rawAt,bump_add]
    intro k lt
    rw [← bump_add,List.getElem_drop]
    exact p.cursor.src _ _
  have := p.args.depth
  have := p.args.localNat 88 (by decide)
  have := p.args.localNat 56 (by decide)
  have := cell_nat (k := 0) small (by decide)
  have := rawAt_nat (i := j+l) (by omega)
  exact ⟨len.symm ▸ fit,r.delta.bytes src (by omega)
    (by unfold Number.Writes SpanAt; intros; omega),r.head,
    by rw [r.keep _ (by decide),len,p.cursor.last],r.ptr⟩

variable [Separate σ] [StackModel σ]

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
