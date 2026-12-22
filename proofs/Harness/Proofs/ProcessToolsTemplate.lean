import Harness.Proofs.ProcessToolsData
import Harness.Proofs.ProcessToolsChoice

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.CoreTransfer
open JobChannel.Controller (word)
open _root_.JobChannel.Harness
open ToolsShared ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ArgvWords (m : Mem) : Prop :=
  ∀ x ∈ ([0xc0a0,0xc0a8,0xc0b0] : List Nat),
    memLoad m (pcAt x) 64 = word (fileWord x)

variable {m m' : Mem} {s t : CPU} {f : Frame} {a : Tools.Action} {P : Nat → Prop}

theorem DataWords.argv (h : DataWords m) : ArgvWords m := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> exact h _ (by decide) (by decide)

theorem ArgvWords.move (h : ArgvWords m)
    (keep : ∀ x ∈ ([0xc0a0,0xc0a8,0xc0b0] : List Nat),
      memLoad m' (pcAt x) 64 = memLoad m (pcAt x) 64) : ArgvWords m' :=
  fun x hx => (keep x hx).trans (h x hx)

theorem ArgvWords.kept (h : ArgvWords m) (d : Changed m m' P)
    (off : ∀ j, 0x10000c0a0 ≤ j → j < 0x10000c0b8 → ¬ P j) : ArgvWords m' := by
  apply h.move
  intro x hx
  have range : 0x10000c0a0 ≤ (pcAt x).toNat ∧ (pcAt x).toNat+8 ≤ 0x10000c0b8 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> decide
  exact d.load _ _ (by omega) (fun j _ _ => off j (by omega) (by omega))

end JobChannel.HTTPS.Agent.ProcessTools
