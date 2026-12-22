import Harness.Proofs.Guarantees.WorkListSpec
import Harness.Proofs.ProcessResultsListTail

set_option autoImplicit false
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness
open Harness.Spec.Headline
open Harness.Proofs.ProcessWorkspace.WorkList (flag)

structure Caller (root s : CPU) (a : Tools.Action) : Prop where
  saved : SavedSlots root s
  low : 0x103ef0408 ≤ (stackPtr s).toNat
  space : StackRoom s
  bp : gpr s 5 = stackPtr s + 0xc0
  image : Loaded s.external
  path : Resident s.external 0x10002c0d0 (a.first.bytes ++ [0])
  len : a.first.bytes.length ≤ 255
  clean : 0 ∉ a.first.bytes

structure Opening (root s : CPU) (a : Tools.Action) : Prop extends Caller root s a where
  request : Request s 0x1a42
  nr : gpr s 0 = 4
  ptr : gpr s 7 = 0x10002c0d0
  flags : gpr s 6 = 0
  md : gpr s 2 = 0
  zero : gpr s 15 = 0
  buf : Accum s []

structure Reading (root s : CPU) (a : Tools.Action) (xs : Bytes) : Prop extends Caller root s a where
  request : Request s 0x1a8a
  nr : gpr s 0 = 11
  fd : gpr s 7 = 2
  ptr : gpr s 6 = 0x100040350
  cap : gpr s 2 = 8192
  base : gpr s 13 = 0x10000c000
  handle : gpr s 14 = 2
  input : gpr s 15 = 0x100040350
  status : memLoad s.external (flag s) 64 = 1
  buf : Accum s xs

structure Closing (root s : CPU) (a : Tools.Action) (ok : Bool) (xs : Bytes) : Prop
    extends Caller root s a where
  request : Request s 0x1b17
  nr : gpr s 0 = 5
  fd : gpr s 7 = 2
  status : memLoad s.external (flag s) 64 = (if ok then 1 else 0)
  buf : if ok then Accum s xs else Assembled s xs

structure Steps : Prop where
  start : ∀ {s f a}, Entry s f a → a.tool = .listDir →
    ∃ t, Route s t ∧ Opening s t a
  denied : ∀ {r k n e root s t a}, Opening root s a → Resume r k n e s t 0x1a42 →
    e.code r < 0 → ∃ u, Route t u ∧ Output root u (false,ResultIO.failure "open" a.first.bytes (e.code r))
  first : ∀ {r k n e root s t a}, Opening root s a → Resume r k n e s t 0x1a42 →
    e.code r = 2 → ∃ u, Route t u ∧ Reading root u a []
  more : ∀ {r k n e root s t a xs raw names}, Reading root s a xs → Resume r k n e s t 0x1a8a →
    0 < e.code r → Records raw names → e.code r = raw.length → raw.length ≤ 4096 →
    Resident t.external 0x100040350 raw →
    ∃ u, Route t u ∧ Reading root u a (xs ++ names.flatMap ResultIO.listEntry)
  eof : ∀ {r k n e root s t a xs}, Reading root s a xs → Resume r k n e s t 0x1a8a →
    e.code r = 0 → ∃ u, Route t u ∧ Closing root u a true xs
  failed : ∀ {r k n e root s t a xs}, Reading root s a xs → Resume r k n e s t 0x1a8a →
    e.code r < 0 → ∃ u, Route t u ∧ Closing root u a false
      (xs ++ ResultIO.failure "getdents64" a.first.bytes (e.code r))
  done : ∀ {r k n e root s t a ok xs}, Closing root s a ok xs → Resume r k n e s t 0x1b17 →
    ∃ u, Route t u ∧ Output root u (ok, if ok && xs.isEmpty then literal "(empty directory)" else xs)

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
