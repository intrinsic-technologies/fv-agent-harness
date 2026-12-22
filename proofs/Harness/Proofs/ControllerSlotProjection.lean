import Harness.Proofs.ControllerTransferProjection

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Core
open Kernel.Spec Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness Controller Controller.Dispatch
open Pipes (sent taken written read Frames)
open X86.Machine JobChannel.Startup
open JobChannel.Controller.Writing
open JobChannel.Startup.Virtual
open scoped JobChannel.Broker.Linked.Binary.Slot3

theorem fits : Window.Fits c6iMetalLayout 2 := by decide

def home := Window.home fits
abbrev CPU := Cpu home Slot2.pages

inductive Shadow (r : KernelRun) (k n : Nat) : Ports → Nat → CPU → Ports → Prop
  | finish {i u q} : Matches r k i n q q → Shadow r k n q i u q
  | call {last i j u a v p q back} :
      Travel u a → a.RIP = pcAt 0xb00 → Cycle a p v q back →
      Matches r k i j p q →
      (back = true → Shadow r k n last j v q) →
      (back = false → q = last ∧ Matches r k j n q q) →
      Shadow r k n last i u p

variable {r : KernelRun} {k n i j : Nat} {p q : Ports}
variable {last : Ports} {a : CPU}

theorem Shadow.trace (h : Shadow r k n last i a p) : Dispatch.Trace last a p := by
  induction h with
  | finish => exact .nil _
  | call go pc call _ _ stop ih => exact .step go pc call ih (fun back => (stop back).1)

theorem Shadow.cover (h : Shadow r k n last i a p) (prev : Same r k i p) :
    Same r k n last := by
  induction h with
  | finish tail => exact tail.advance prev
  | @call last i j u a v p q back _ _ _ transfer _ stop ih =>
    have sync := transfer.advance prev
    cases flag : back with
    | true => exact ih flag sync
    | false =>
      obtain ⟨eq,tail⟩ := stop flag
      rw [← eq]
      exact tail.advance sync

end JobChannel.HTTPS.Agent.Core
