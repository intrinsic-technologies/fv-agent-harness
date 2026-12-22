import Harness.Proofs.ProcessResultsLibrary

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word)

def AppendChar : Prop :=
  ∀ {s a : CPU} {xs : Bytes} {b : UInt8} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    gpr s 7 = 0x10000c000 → octet s 6 = b.toBitVec →
    ToolsTrace.Pushed s a 0x1210 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ [b])

def AppendString : Prop :=
  ∀ {s a : CPU} {src : Word} {xs bs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    (0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000) →
    (0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200) →
    ToolsArgs.CStringAt s src bs → gpr s 7 = 0x10000c000 → gpr s 6 = src →
    ToolsTrace.Pushed s a 0x1190 (pcAt ret) → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ bs)

structure TailReturn (s t : CPU) (ret : Nat) (out : Bytes) : Prop where
  route : Route s t
  ready : ReadyToStep t
  rip : t.RIP = pcAt ret
  buf : Accum t out
  frame : Changed s.external t.external (libraryWrites s)
  sp : stackPtr t = stackPtr s + 8
  keep : Keep s t [0,1,2,4,6,7,8,9,10,11]

def TailString : Prop :=
  ∀ {s : CPU} {src : Word} {xs bs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    (0x100003000 ≤ src.toNat ∧ src.toNat + bs.length + 1 ≤ 0x100047000) →
    (0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200) →
    ToolsArgs.CStringAt s src bs → gpr s 7 = 0x10000c000 → gpr s 6 = src →
    ReadyToStep s → s.RIP = pcAt 0x1190 → stackTop s = pcAt ret →
    ToolsTrace.needed (pcAt ret) = 0 → (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, TailReturn s t ret (xs ++ bs)

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
