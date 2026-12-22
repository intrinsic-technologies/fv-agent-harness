import Harness.Proofs.HighPageSpec
import Harness.Proofs.LibTablesGeneric

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPage
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

private theorem stores {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s t : X86.State σ} (p : Launch.Machine.StartupPath s t) :
    PageStores s t := by
  induction p with
  | nil => exact .nil _
  | cons _ edge store _ ih =>
    refine .cons edge ?_ ih
    cases store with
    | still mem => exact .still mem
    | above delta low => exact .above delta low

theorem consume : Consume := by
  intro σ _ _ _ _ _ _ _ _ s p file frame args input high
  have limit : (pcAt 0x49b8).toNat < memoryLimit σ :=
    Nat.lt_of_lt_of_le (by decide) frame.wide
  obtain ⟨a,check⟩ := Launch.Machine.consume_page frame limit args input high file
  refine ⟨a,?_⟩
  split at check
  · rename_i yes
    obtain ⟨pending,finish⟩ := check
    rw [ite_eq_left yes]
    refine ⟨stores pending.path,pending.path.localSteps,pending,?_⟩
    intro b response
    obtain ⟨t,result,path⟩ := finish b response
    refine ⟨t,result,stores path,path.localSteps,?_⟩
    intro v ok
    have mac := (result.valid v ok).mac
    unfold Page.parse at ok
    split at ok <;> try contradiction
    cases ok
    exact mac
  · rename_i no
    rw [ite_eq_right no]
    exact ⟨stores check.2,check.2.localSteps,check.1⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPage
