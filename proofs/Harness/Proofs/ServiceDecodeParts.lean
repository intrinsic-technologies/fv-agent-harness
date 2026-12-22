import Harness.Proofs.ServiceDecodePartsFirst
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

namespace Parts
variable {mode : Bool} {obj addr : Nat} {f : Fields.Index} {expected : Bytes}
variable {tab : Table}

def parts (tab : Table) (mode : Bool) (expected : Bytes) (obj : Nat) (items : List Item) :
    Option (List Item) :=
  if obj = 0 then (if mode then none else some items)
  else if (tab.row obj).kind = 2 then
    if mode = true ∧ obj+1 = (tab.row obj).next then none
    else if obj+1 < (tab.row obj).next then loop tab mode expected obj tab.limit (obj+1) items
    else some items
  else none

omit [Bindings] in
theorem summaryText : Fields.CName 0x27786 (literal "summary_text") := by decide +kernel
omit [Bindings] in
theorem reasoningText : Fields.CName 0x2788f (literal "reasoning_text") := by decide +kernel
omit [Bindings] in
theorem outputText : Fields.CName 0x2745f (literal "output_text") := by decide +kernel

variable [Separate σ] [StackModel σ]

theorem parts_run (site : Binary.Site partsCode s 0x472c) (args : Args s ancestor)
    (h : Contains s.external tab) (range : obj < tab.limit)
    (arg : dword s 7 = BitVec.ofNat 32 obj)
    (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr)
    (dst : gpr s 2 = if mode then frameAt ancestor 480 else 0)
    (batch : Batch ancestor s.external items) :
    ∃ u, Result s u ancestor (parts tab mode expected obj items) := by
  have := h.bound
  have small : obj ≤ 65536 := by omega
  obtain ⟨t,p,idx,label,loc⟩ := enter site args small arg
  have target := loc.trans dst
  unfold parts
  split
  · next zero =>
    rw [ite_eq_left zero] at p
    exact missing p target batch
  · next nz =>
    rw [ite_eq_right nz] at p
    have start := array p idx label target h (by omega) range
    split at start
    · next arr =>
      rw [ite_eq_left arr]
      obtain ⟨a,pa⟩ := start
      have row := h.link obj (by omega) range
      have masked := prepare pa small row.bound row.next
      split at masked
      · next bad => rw [ite_eq_left bad]; exact masked
      · next ok =>
        rw [ite_eq_right ok]
        obtain ⟨b,pb⟩ := masked
        have next := first pb small row.bound batch
        split at next
        · next more =>
          rw [ite_eq_left more]
          obtain ⟨c,pc⟩ := next
          have := h.top obj (by omega) range
          exact loop_run pc h (by omega) (by omega) more range name ptr tab.limit (by omega)
        · next last => rw [ite_eq_right last]; exact next
    · next bad => rw [ite_eq_right bad]; exact start

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
