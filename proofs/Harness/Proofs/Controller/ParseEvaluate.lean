import Harness.Proofs.Controller.ParseBatch
import Harness.Proofs.Controller.ParseEpilogue
import Harness.Proofs.Controller.ParseResult
import Harness.Proofs.Controller.ParsePrepare

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

open _root_.JobChannel.Harness

omit [Bindings] in
theorem idCount (xs : List Item) : (ids xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have := countOne x
    rw [headIds,List.length_append,List.length_cons]
    omega

theorem Records.same (r : Records s idx pos seen batch) (e : t.external = s.external)
    (le : idx + batch.length ≤ 8) : Records t idx pos seen batch := by
  induction batch generalizing idx pos seen with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at le
    rw [Records] at r ⊢
    have h : idx < 8 := by omega
    exact ⟨r.1.keep (.still e) localSafe h (rowOrder (i := idx+1) h),ih r.2 (by omega)⟩

variable [StackModel σ] [Separate σ]

theorem evaluate (p : Active img s 0x520) (f : parseCode.found img)
    (text : utfCode.found img) (l : Loop s size batch.length 0 1 0 keys.length)
    (known : Known s keys) (src : Suffix s 1 size (batch.flatMap Item.encode))
    (valid : ValidBatch keys batch) (limit : (keys ++ ids batch).length ≤ 4096)
    (stack : Upper s savedSP (saved origin)) :
    ∃ t, CheckedRun s t ∧ Patch s t (arrays 0 keys.length) ∧
      Returned img origin t (result (ids batch).length) ∧
      Records t 0 1 keys.length batch ∧ Known t (keys ++ ids batch) := by
  have fit : 0 < batch.length ∧ batch.length ≤ 8 := valid.1
  obtain ⟨a,pa,la,ha,ka,flag⟩ := rows f text p l known src fit.1 (Nat.zero_add _)
    fit.2 (Nat.le_refl _) valid.2.1 valid.2.2.1 limit
  rw [Nat.zero_add] at la
  have after := stack.move pa.patch.change (Nat.le_refl _)
  obtain ⟨b,pb,frame,sp,val⟩ := conclude pa.atEnd f la flag
    (itemLimit (Nat.le_trans (idCount batch) fit.2)) after
  obtain ⟨t,pt,mem,ret⟩ := epilogue frame f sp val
  have eq := mem.trans pb.mem
  exact ⟨t,(pa.route.join (.parser pb.encoded)).join pt,pa.patch.then (.still eq),ret,
    ha.same eq (by omega),ka.same eq⟩

end Parsing

end JobChannel.Controller
