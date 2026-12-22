import Harness.Proofs.ServiceDecodePartsEmpty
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
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

variable {tag id data : Nat}

theorem Invoke.addArgs (w : Invoke t u 0x48b6 j) (parent : ReplyArgs ancestor)
    (loc : gpr t 7 = frameAt ancestor 480)
    (above : (stackPtr t).toNat ≤ (frameAt ancestor 480).toNat)
    (batch : Batch ancestor t.external items)
    (tagReg : dword t 6 = BitVec.ofNat 32 tag)
    (idReg : dword t 2 = BitVec.ofNat 32 id)
    (valReg : dword t 1 = BitVec.ofNat 32 data)
    (name : if id = 0 then xs = [] else StringRow t.external id xs)
    (payload : StringRow t.external data ys) :
    AddArgs u ancestor items.length (serialize items).length tag id data xs ys ∧
    Batch ancestor u.external items := by
  have := w.spNat
  have := w.depth
  have := parent.depth
  have := parent.localNat 480 (by decide)
  have off : TableAway (Spills t 1) := by unfold TableAway Spills; intros; omega
  have copied := batch.move parent w.diff off (by unfold BatchArea Spills; intros; omega)
  refine ⟨⟨w.args,parent,(w.keep _ (by decide)).trans loc,by omega,copied.count,copied.size,
    copied.row,copied.cap,?_,?_,?_,?_,payload.transport w.diff off⟩,copied⟩
  · rw [dword,w.keep 6 (by decide)]; exact tagReg
  · rw [dword,w.keep 2 (by decide)]; exact idReg
  · rw [dword,w.keep 1 (by decide)]; exact valReg
  · split at name
    · next z => rw [ite_eq_left z]; exact name
    · next nz => rw [ite_eq_right nz]; exact name.transport w.diff off

end JobChannel.HTTPS.Agent.ServiceElf.Decode
