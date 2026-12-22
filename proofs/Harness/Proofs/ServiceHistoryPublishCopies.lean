import Harness.Proofs.ServiceHistoryPublish

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem head (src : Static m x (xs ++ ys)) : Static m x xs := by
  have range := src.range
  have lim := src.low
  rw [List.length_append] at range lim
  exact ⟨⟨by unfold Readable Writable at *; omega,src.data.head⟩,by omega⟩

theorem Plan.copy (p : Plan m state proj body)
    (d : Delta m m' (CopyWrites t x n)) (room : Space t 16)
    (toProj : x = projectPtr ∧ n = proj.length ∨
     x = bump providerPtr body.length ∧ body.length+n ≤ 0x400000) :
    Plan m' state proj body := by
  have sz := p.small
  have bound := p.hist.small
  have a : projectPtr.toNat = 0x1001666a0 := rfl
  have b : (bump providerPtr body.length).toNat = 0x100466740 + body.length :=
    addr _ _ (by change 0x100466740 + _ < _; omega)
  unfold Space at room
  rcases toProj with ⟨rfl,rfl⟩ | ⟨rfl,bnd⟩
  all_goals apply p.move d <;> unfold Free CopyWrites Below Span <;> intros <;> omega

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
