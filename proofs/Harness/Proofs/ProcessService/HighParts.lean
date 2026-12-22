import Harness.Proofs.ProcessService.HighPartsArray
import Harness.Proofs.ProcessService.HighPartsFields
import Harness.Proofs.ProcessService.HighPartsText
import Harness.Proofs.ProcessService.HighPartsStage

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v ancestor : X86.State σ} {i j k n pc obj addr stop : Nat} {x : Word}
  {P : Nat → Prop} {mode : Bool} {items : List Item} {f : Fields.Index}
  {tab : Table} {bs xs ys expected : Bytes}

variable [Separate σ] [StackModel σ]

theorem part_run (unpack : HighUnpack) (cmp : HighStrcmp)
    (label : Decode.Checked.HighLabel) (add : Decode.Checked.HighAdd)
    (p : Active s t ancestor 0x47cb obj i mode items)
    (h : Contains s.external tab) (pos : 0 < i) (lt : i < tab.limit)
    (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr) :
    Reached s ancestor obj i mode (part tab mode expected i items) := by
  have run := checkFields unpack p h pos lt
  unfold part
  cases eq : tab.fields i with
  | none => rw [eq] at run; exact run
  | some f =>
    rw [eq] at run
    dsimp only [Option.bind_eq_bind,Option.bind] at *
    have bounds := h.below pos lt eq
    split at run
    · next ok =>
      rw [ite_eq_left ok]
      obtain ⟨a,pa⟩ := run
      have typed := checkType cmp pa h bounds name ptr
      split at typed
      · next yes =>
        rw [ite_eq_left yes]
        obtain ⟨b,pb⟩ := typed
        have text := checkText label pb h bounds
        split at text
        · next valid =>
          rw [ite_eq_left valid]
          obtain ⟨c,pc⟩ := text
          exact projectText_run add pc h bounds valid
        · next bad => rw [ite_eq_right bad]; exact text
      · next bad => rw [ite_eq_right bad]; exact typed
    · next bad => rw [ite_eq_right bad]; exact run

theorem loop_run (unpack : HighUnpack) (cmp : HighStrcmp)
    (label : Decode.Checked.HighLabel) (add : Decode.Checked.HighAdd)
    (p : Active s t ancestor 0x47cb obj i mode items)
    (h : Contains s.external tab) (valid : 0 < obj) (lower : obj < i) (lt : i < (tab.row obj).next)
    (range : obj < tab.limit) (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr)
    (fuel : Nat) (enough : (tab.row obj).next ≤ i + fuel) :
    ∃ u, Result s u ancestor (loop tab mode expected obj fuel i items) := by
  have := h.top obj valid range
  induction fuel generalizing t i items with
  | zero => omega
  | succ fuel ih =>
    have row := h.link i (by omega) (by omega)
    have := row.step
    have step := part_run unpack cmp label add p h (by omega) (by omega) name ptr
    rw [loop]
    cases eq : part tab mode expected i items with
    | none => rw [eq] at step; exact step
    | some out =>
      rw [eq] at step
      obtain ⟨v,pv⟩ := step
      have adv := advance pv h valid lower lt range
      dsimp only
      split at adv
      · next more =>
        rw [ite_eq_left more]
        obtain ⟨w,pw⟩ := adv
        exact ih pw (by omega) more (by omega)
      · next stop => rw [ite_eq_right stop]; exact adv

theorem parts_run (unpack : HighUnpack) (cmp : HighStrcmp)
    (label : Decode.Checked.HighLabel) (add : Decode.Checked.HighAdd)
    (site : Binary.Site partsCode s 0x472c) (args : Args s ancestor)
    (h : Contains s.external tab) (range : obj < tab.limit)
    (arg : dword s 7 = BitVec.ofNat 32 obj)
    (name : Fields.CName addr expected) (ptr : gpr s 6 = pcAt addr)
    (dst : gpr s 2 = if mode then frameAt ancestor 480 else 0)
    (batch : Batch ancestor s.external items) (safe : SafeReturn (stackTop s)) :
    ∃ u, Result s u ancestor (parts tab mode expected obj items) := by
  have := h.bound
  have small : obj ≤ 65536 := by omega
  obtain ⟨t,p,idx,src,loc⟩ := enter site args small arg safe
  have target := loc.trans dst
  unfold parts
  split
  · next zero =>
    rw [ite_eq_left zero] at p
    exact missing p target batch
  · next nz =>
    rw [ite_eq_right nz] at p
    have start := array p idx src target h (by omega) range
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
          exact loop_run unpack cmp label add pc h (by omega) (by omega) more range name ptr tab.limit (by omega)
        · next last => rw [ite_eq_right last]; exact next
    · next bad => rw [ite_eq_right bad]; exact start

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts

theorem highParts (unpack : HighUnpack) (cmp : Transport.HighStrcmp)
    (label : Decode.Checked.HighLabel) (add : Decode.Checked.HighAdd) : HighParts := by
  intro σ pm b tr ev mm dm sep sm s ancestor tab obj addr expected mode items
  exact Certified.parts_run unpack cmp label add

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts
