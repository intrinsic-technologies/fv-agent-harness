import Harness.Proofs.Guarantees.WorkListSteps
import Harness.Proofs.ProcessResultsListGuardSpec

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

structure GuardedSteps : Prop where
  start : ∀ {s f a}, Entry s f a → a.tool = .listDir →
    ∃ t, Safe s t ∧ Route s t ∧ Opening s t a
  denied : ∀ {r k n e root s t a}, Opening root s a → Resume r k n e s t 0x1a42 →
    e.code r < 0 → ∃ u, Safe t u ∧ Route t u ∧
      Output root u (false,ResultIO.failure "open" a.first.bytes (e.code r))
  first : ∀ {r k n e root s t a}, Opening root s a → Resume r k n e s t 0x1a42 →
    e.code r = 2 → ∃ u, Safe t u ∧ Route t u ∧ Reading root u a []
  more : ∀ {r k n e root s t a xs raw names}, Reading root s a xs → Resume r k n e s t 0x1a8a →
    0 < e.code r → Records raw names → e.code r = raw.length → raw.length ≤ 4096 →
    Resident t.external 0x100040350 raw →
    ∃ u, Safe t u ∧ Route t u ∧ Reading root u a (xs ++ names.flatMap ResultIO.listEntry)
  eof : ∀ {r k n e root s t a xs}, Reading root s a xs → Resume r k n e s t 0x1a8a →
    e.code r = 0 → ∃ u, Safe t u ∧ Route t u ∧ Closing root u a true xs
  failed : ∀ {r k n e root s t a xs}, Reading root s a xs → Resume r k n e s t 0x1a8a →
    e.code r < 0 → ∃ u, Safe t u ∧ Route t u ∧ Closing root u a false
      (xs ++ ResultIO.failure "getdents64" a.first.bytes (e.code r))
  done : ∀ {r k n e root s t a ok xs}, Closing root s a ok xs → Resume r k n e s t 0x1b17 →
    ∃ u, Safe t u ∧ Route t u ∧ Output root u
      (ok, if ok && xs.isEmpty then literal "(empty directory)" else xs)

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
