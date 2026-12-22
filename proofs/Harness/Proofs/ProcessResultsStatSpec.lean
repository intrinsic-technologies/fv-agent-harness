import Harness.Proofs.ProcessResultsCommand

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView

structure Fields (s : CPU) (mode uid size : Nat) : Prop where
  modeEq : (memLoad s.external (stackPtr s + 0x50) 32).toNat = mode
  uidEq : (memLoad s.external (stackPtr s + 0x54) 32).toNat = uid
  sizeEq : (memLoad s.external (stackPtr s + 0x58) 64).toNat = size

structure Returned (r : KernelRun) (k : Nat) (a : Tools.Action) (e : ResultIO.Event)
    (s t : CPU) : Prop extends SavedSlots s t where
  site : Binary.Site ToolsEffects.body1b4c t 0x1b61
  bp : gpr t 5 = gpr s 5
  buf : PartialReply t []
  first : Resident t.external 0x10002c0d0 (ToolsArgs.outputs a).first
  result : (gpr t 0).toInt = e.code r
  file : ResultIO.FileCall r k e (.stat (Workspace.work a.first))
  fields : 0 ≤ e.code r →
    let m := fsRam r e.issue
    ∃ u, Files.AtPath m (Workspace.work a.first) u ∧
      Fields t (Files.mode m u) (Files.owner m u) (Files.size m u)

def Call (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live j s}, Session r k n i f a live → a.tool = .stat →
    live [] j s → Entry s f a →
    ∃ e l t, j ≤ l ∧ live [e] l t ∧ Returned r k a e s t

def Format : Prop :=
  ∀ {r k} {a : Tools.Action} {e s t f}, a.tool = .stat → Entry s f a → Returned r k a e s t →
    ∃ u o, Route t u ∧ ResultIO.Invoke r k a [e] o ∧ Output s u (ResultIO.formatted a o)

def Replay (r : KernelRun) (k n : Nat) : Prop := Command r k n .stat

end JobChannel.HTTPS.Agent.ProcessResults.Stat
