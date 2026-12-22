import Harness.Proofs.ResultErrorPath
import Harness.Proofs.ProcessResultsOverflowSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Overflow
open _root_.JobChannel.Harness (literal)

structure Library (g : Prop) : Prop where
  string : ∀ {s a : CPU} {src : Word} {xs bs : Bytes} {ret : Nat}, Accum s xs →
    ToolsShared.Room s →
    (0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000) →
    (0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200) →
    ToolsArgs.CStringAt s src bs → gpr s 7 = 0x10000c000 → gpr s 6 = src →
    ToolsTrace.Pushed s a 0x1190 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ bs) ∧ (g → Safe a t)
  signed : ∀ {s a : CPU} {xs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    gpr s 7 = 0x10000c000 → ToolsTrace.Pushed s a 0x1330 (pcAt ret) →
    (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ literal (toString (gpr s 6).toInt)) ∧ (g → Safe a t)
  char : ∀ {s a : CPU} {xs : Bytes} {b : UInt8} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    gpr s 7 = 0x10000c000 → octet s 6 = b.toBitVec →
    ToolsTrace.Pushed s a 0x1210 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ [b]) ∧ (g → Safe a t)
  tail : ∀ {s : CPU} {src : Word} {xs bs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    (0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000) →
    (0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200) →
    ToolsArgs.CStringAt s src bs → gpr s 7 = 0x10000c000 → gpr s 6 = src →
    ReadyToStep s → s.RIP = pcAt 0x1190 → stackTop s = pcAt ret →
    ToolsTrace.needed (pcAt ret) = 0 → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, TailReturn s t ret (xs ++ bs) ∧ (g → Safe s t)

theorem Library.basic (str : AppendString) (decimal : SignedDecimal) (ch : AppendChar)
    (tail : TailString) : Library False := by
  constructor
  · intro s a src xs bs ret buf room range sep data dst arg call low
    obtain ⟨t,out⟩ := str buf room range sep data dst arg call low
    exact ⟨t,out,False.elim⟩
  · intro s a xs ret buf room dst call low
    obtain ⟨t,out⟩ := decimal buf room dst call low
    exact ⟨t,out,False.elim⟩
  · intro s a xs b ret buf room dst arg call low
    obtain ⟨t,out⟩ := ch (b := b) buf room dst arg call low
    exact ⟨t,out,False.elim⟩
  · intro s src xs bs ret buf room range sep data dst arg ready ip top flags low
    obtain ⟨t,out⟩ := tail buf room range sep data dst arg ready ip top flags low
    exact ⟨t,out,False.elim⟩

end JobChannel.HTTPS.Agent.ProcessResults.Err
