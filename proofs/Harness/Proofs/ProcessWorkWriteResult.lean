import Harness.Proofs.ProcessResultsWriteFileSpec

noncomputable section

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkWrite

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open ProcessResults (Entry Session SavedSlots)
open Kernel.Spec.Guarantees.ProcessView (Next)

structure EventAt (r : KernelRun) (k n : Nat) (e : ResultIO.Event)
    (attempt : Workspace.Attempt) : Prop where
  next : Next r.state 1 e.issue e.resume
  bound : e.resume ≤ k+n
  file : ResultIO.FileCall r k e attempt.op
  outcome : ToolIO.Outcome r e.issue (k+n) 1 attempt

inductive Events (r : KernelRun) (k n : Nat) :
    List ResultIO.Event → List Workspace.Attempt → Prop
  | nil : Events r k n [] []
  | cons {e es x xs} : EventAt r k n e x → Events r k n es xs →
      Events r k n (e :: es) (x :: xs)

def writeResult (r : KernelRun) (a : Tools.Action) (c : Workspace.Choices)
    (middle : List ResultIO.Event) : Int :=
  if (Workspace.writeFull a.value c.chunks).2 then a.value.length
  else (middle.getLast?.map (fun e => e.code r)).getD 0

def Returned (r : KernelRun) (k n : Nat) (s t : CPU) (a : Tools.Action)
    (es : List ResultIO.Event) : Prop :=
  SavedSlots s t ∧ ∃ c : Workspace.Choices, Events r k n es (Workspace.invoke a c) ∧
    ∃ first : ResultIO.Event,
      (c.opened = false ∧ es = [first] ∧ ProcessResults.WriteFile.Returned t a 0x192b ∧
        first.code r < 0 ∧ (gpr t 0).toInt = first.code r) ∨
      (c.opened = true ∧ ∃ middle last, es = first :: (middle ++ [last]) ∧
        ProcessResults.WriteFile.Returned t a 0x1956 ∧ first.code r = 2 ∧
        (gpr t 14).toInt = writeResult r a c middle ∧
        ((gpr t 14).toInt < 0 ∨ (gpr t 14).toInt = a.value.length))

def ResultPath (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live j s}, Session r k n i f a live → a.tool = .writeFile →
    live [] j s → Entry s f a →
    ∃ es l t, j ≤ l ∧ live es l t ∧ Returned r k n s t a es

end Harness.Proofs.ProcessWorkWrite
