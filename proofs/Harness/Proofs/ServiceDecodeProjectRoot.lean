import Harness.Proofs.ServiceDecodeProjectRootResult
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

namespace Projection
variable {tab : Table} {f : Fields.Index}

omit [Bindings] in
theorem projectIndex (out : output tab rootModel = some (a,seen))
    (result : project tab rootModel = some (i,items)) : i = a := by
  unfold project at result
  rw [out] at result
  simp only [bind,Option.bind_some] at result
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨xs,_,last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp last
  have endEq : some (a,xs) = some (i,items) := eq
  exact (Prod.mk.inj (Option.some.inj endEq)).1.symm

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
