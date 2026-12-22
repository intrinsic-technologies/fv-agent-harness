import Harness.Proofs.Controller.ParseCode
import Harness.Proofs.Controller.UtfCode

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
variable [DataModel σ] {cnt size calls start idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

def Within (s : X86.State σ) := Member parseCode s ∨ Member utfCode s

inductive Run : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : Run s s
  | cons {s t u : X86.State σ} : Within s → stepTo s t → Run t u → Run s u

section
omit [MemoryModel σ] [DataModel σ]

omit [PhysicalMemory σ] [Bindings] translation events in
private theorem in_parser (rip : s.RIP = pcAt i)
    (range : 0x4c0 ≤ i ∧ i < 0x832) : Member parseCode s := by
  have small : 0x100000000 + i < 2^64 := by omega
  rw [Member,rip]
  have value : (pcAt i).toNat = 0x100000000 + i := by
    change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 i).toNat = _
    rw [← BitVec.ofNat_add]
    exact Nat.mod_eq_of_lt small
  rw [value]
  change 0x1000004c0 ≤ _ ∧ _ < 0x1000004c0 + 882
  omega

end

omit [DataModel σ]

inductive CheckedRun : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : CheckedRun s s
  | cons {s t u : X86.State σ} : Within s → Compiled.Step s t → CheckedRun t u → CheckedRun s u

theorem CheckedRun.forget (p : CheckedRun s t) : Run s t := by
  induction p with
  | nil => exact .nil _
  | cons m st _ ih => exact .cons m st.machine ih

theorem CheckedRun.join (p : CheckedRun s t) (q : CheckedRun t u) : CheckedRun s u := by
  induction p with
  | nil => exact q
  | cons m st _ ih => exact .cons m st (ih q)

theorem CheckedRun.parser (p : Compiled.Route parseCode s t) : CheckedRun s t := by
  induction p with
  | nil => exact .nil _
  | cons m st _ ih => exact .cons (.inl m) st ih

theorem CheckedRun.text (p : Compiled.Route utfCode s t) : CheckedRun s t := by
  induction p with
  | nil => exact .nil _
  | cons m st _ ih => exact .cons (.inr m) st ih

theorem CheckedRun.single (rip : s.RIP = pcAt i) (step : Compiled.Step s t)
    (range : 0x4c0 ≤ i ∧ i < 0x832 := by decide) : CheckedRun s t := by
  exact .cons (.inl (in_parser rip range)) step (.nil _)

end Parsing

end JobChannel.Controller
