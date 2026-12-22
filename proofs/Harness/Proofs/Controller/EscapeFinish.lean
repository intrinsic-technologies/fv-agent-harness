import Harness.Proofs.Controller.EscapeStart
import Harness.Proofs.Controller.EscapeRestore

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

variable [StackModel σ]

theorem finishEscape (p : Encoded img s t d raw) (f : Routines img ed)
    (old : Upper t (escapeSP+8) (savedMain origin [pcAt j]))
    (low : (pcAt j).toNat < 0x100100000) :
    ∃ u, Closed img origin t u j recordSP (success d.length (Harness.escape raw).length) := by
  obtain ⟨a,pa,ea⟩ := atc3e (p.flow.last.start f.escape)
  obtain ⟨b,pb,eb⟩ := atc42 pa
  obtain ⟨c,pc,ec⟩ := atc45 pb
  have sp : stackPtr c = escapeSP+8 := by
    change gpr c 4 = _
    rw [ec,eb,ea]
    change stackPtr t + 8 = _
    rw [p.flow.last.depth]
  have value : gpr c 0 = success d.length (Harness.escape raw).length := by
    have v : gpr c 0 = (((octet t 12).setWidth 64).setWidth 32 &&& 1).setWidth 64 := by
      rw [ec,eb,dword,ea]; rfl
    rw [v,p.flag,success]
    split <;> decide
  obtain ⟨u,r⟩ := restoreEscape (prepareRestore p.flow.last pc sp old) f.escape sp value low
  exact ⟨u,r.point,fun dead => (CheckedTravel.path pc.encoded).join (r.route dead),r.eq.trans pc.mem,r.depth,r.regs,r.value⟩

end Writing

end JobChannel.Controller
