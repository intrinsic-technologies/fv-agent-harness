import Harness.Proofs.ServiceHttpFieldSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i j k n : Nat} {h : Fields}
    {xs ys name value tail : Bytes} {env : Environment σ}

structure ReadyField (s : X86.State σ) (n : Nat) (h : Fields) (name value : Bytes) : Prop where
  pending : Pending s n h
  text : ValueAt s (gpr s 12) name value
  prev : gpr s 13 + 1 = gpr s 12

theorem ReadyField.localStep (a : ReadyField s n h name value)
    (q : FrameAt s i) (p : Local s t j 0) (kept : Kept s t) : ReadyField t n h name value :=
  ⟨a.pending.path q p kept,by rw [kept 12 (by decide)]; exact a.text.localStep p,
    by rw [kept 13 (by decide),kept 12 (by decide),a.prev]⟩

omit [Bindings] in
theorem splitNonempty (ok : splitField xs = some (name,value)) : name ≠ [] := by
  rcases colonParts xs with ⟨_,e⟩|⟨a,b,_,_,_,e⟩
  · rw [e] at ok; contradiction
  rw [e] at ok
  split at ok
  · contradiction
  rename_i ne
  have eq := congrArg Prod.fst (Option.some.inj ok)
  change a = name at eq
  intro bad
  rw [eq,bad] at ne
  exact ne rfl

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
