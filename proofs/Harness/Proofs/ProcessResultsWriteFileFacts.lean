import Harness.Proofs.ProcessResultsWriteFileSpec
import Harness.Proofs.ProcessResultsDecimalLength
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessResults.WriteFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {s t u : CPU} {f : Frame} {a : Tools.Action} {pc : Nat}

theorem literal_append (x y : String) : literal (x ++ y) = literal x ++ literal y :=
  ByteArray.toList_data_append (l := x.toUTF8) (l' := y.toUTF8)

theorem countString {v : Word} {n : Nat} (value : v.toInt = n) :
    toString v.toInt = toString n := by
  rw [value,Int.toString_eq_repr,Int.repr_eq_ite,ite_eq_left (by omega),
    Int.toNat_natCast,Nat.toString_eq_repr]

theorem signedLength {v : Word} {n : Nat} (value : v.toInt = n) :
    (literal (toString n)).length ≤ 20 := by
  have bound := Decimal.signedLength v
  rw [countString value] at bound
  exact bound

theorem pathClean (prepared : Tools.prepare f = some a) : 0 ∉ a.first.bytes := by
  have good := (Tools.canonical (Tools.prepare_safe prepared).first.2).2.2.2
  intro hit
  unfold Tools.Path.bytes at hit
  rcases List.mem_append.mp hit with bad | tail
  · exact (by decide : (0 : UInt8) ∉ literal "/work") bad
  obtain ⟨part,mem,inside⟩ := List.mem_flatMap.mp tail
  have valid := (good part mem).2.2.1
  simp only [_root_.JobChannel.Harness.text,Bool.and_eq_true,Bool.not_eq_true'] at valid
  have nz : (0 : UInt8) ∉ part := by simpa using valid.1
  exact nz ((List.mem_cons.mp inside).resolve_left (by decide))

theorem room (h : Returned s a pc) : ToolsShared.Room s := by
  have high := h.space.2
  have low := h.low
  unfold ToolsShared.Room
  omega

end JobChannel.HTTPS.Agent.ProcessResults.WriteFile
