import Harness.Proofs.Controller.ParseAddSites
import Harness.Proofs.Controller.ParseIdStores
import Harness.Proofs.Controller.ParseIdLocals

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

omit [Bindings] in
theorem inc32 (h : n+1 < 2^32) : (word32 n + 1).setWidth 64 = word (n+1) := by
  rw [show word32 n + 1 = word32 (n+1) from (BitVec.ofNat_add ..).symm,widen32 h]

variable [Separate σ]

theorem recordCount (p : Active img s 0x7aa) (f : parseCode.found img)
    (l : IdLocals s cnt calls k n) (limit : k < 4096) :
    ∃ t, Flow img s t 0x7b8 (names k) ∧ Quiet s t ∧ gpr t 12 = word (k+1) ∧
      memLoad t.external seenAddr 32 = word32 (k+1) ∧
      Binary.Change s t seenAddr.toNat (seenAddr.toNat+4) := by
  obtain ⟨a,pa,ea⟩ := at7aa (p.start f) (by rw [p.bp]; exact p.space.stack.read _ _)
  obtain ⟨b,pb,eb⟩ := at7ae pa
  rw [p.bp,show basePtr + (-48#64) = usedSlot from rfl,l.used,widen32 (by omega)] at ea
  have used : gpr a 12 = word k := by rw [ea]; rfl
  rw [subword used (by omega),inc32 (by omega)] at eb
  have qb := ((Quiet.refl s).write ea).write eb
  have before := p.read (p := names k) pb (qb 4 (by decide)) (qb 5 (by decide))
  have val : gpr b 12 = word (k+1) := by rw [eb]; rfl
  obtain ⟨t,w⟩ := at7b1 pb.toSite (before.atEnd.space.write _ _ (by decide) (by decide))
  rw [subword val (by omega)] at w
  exact ⟨t,before.join (before.atEnd.stored w (.counter w.change)),qb.same w.regs,
    by rw [w.regs,val],load w (by decide) (by decide),(Binary.Change.still pb.mem).then w.change⟩

end Parsing

end JobChannel.Controller
