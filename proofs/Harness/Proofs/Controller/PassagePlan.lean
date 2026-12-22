import Harness.Proofs.Controller.PassageRows

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

open JobChannel.Broker
open _root_.JobChannel.Harness.Traffic.Atomic
open Dispatch Writing Parsing
variable {p q w y r : Cpu a pages} {k turn idx pos seen : Nat} {ed : Edition}
  {call : Harness.Call} {data sent : Bytes} {rs extra : List Signal}
  {c c' : Harness.Traffic.Channel} {z : Stop (Slot a pages)}
variable {seed : Ram} {net results : Bytes} {last : Ports}
variable {p₀ p₁ p₂ p₃ p₄ : Cpu a pages} {r₀ r₁ r₂ final : Ports} {requests commands : Bytes}
  {cfg : Harness.Config} {stream rest unread : Bytes} {keys : List Bytes}
  {items : List Harness.Item} {history records : List Harness.Record} {frame : Harness.Frame}
  {pipe : Harness.Pipe} {f : Harness.Isolation.Flow} {slot fuel : Nat} {plan : Harness.Plan}
  {work : Harness.Work} {record : Harness.Record}

def Realizes (p : Cpu a pages) (q : Ports) (requests commands : Bytes)
    (plan : Harness.Plan) : Prop :=
  ∃ t r, Reaches p q t r ∧
    Outbox.Drainable .request r.request (requests ++ planned .request plan.writes) ∧
    Outbox.Drainable .command r.command (commands ++ planned .command plan.writes)

def Productive (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin : Cpu a pages) (fuel : Nat) : Prop :=
  ∀ {p : Cpu a pages} {q : Ports} {turn : Nat} {history : List Harness.Record}
    {requests commands net results : Bytes},
    Budget cfg turn fuel history →
    Sending img ed cfg origin p (Harness.prior history) turn (transcript cfg history) →
    AvailableIO q requests commands net results →
    Realizes p q requests commands (Harness.core cfg fuel history net results)

theorem Realizes.prepend (h : Realizes q r₁ requests commands plan) (go : Reaches p r₀ q r₁) :
    Realizes p r₀ requests commands plan := by
  obtain ⟨t,r,run,outputs⟩ := h
  exact ⟨t,r,go.join run,outputs⟩

theorem Realizes.halt (p : Cpu a pages) (io : AvailableIO r₀ requests commands net results)
    (rc : Harness.Exit) : Realizes p r₀ requests commands (Harness.halt rc) := by
  refine ⟨p,r₀,.refl _ _,?_,?_⟩
  · change Outbox.Drainable .request r₀.request (requests ++ [])
    rw [List.append_nil]; exact io.request
  · change Outbox.Drainable .command r₀.command (commands ++ [])
    rw [List.append_nil]; exact io.command

theorem Realizes.request (h : Realizes p r₀ (requests ++ (Harness.Frame.request data).bytes)
    commands plan) : Realizes p r₀ requests commands (plan.prepend [.request data]) := by
  unfold Realizes
  rw [Harness.Plan.prepend,List.singleton_append,(plannedRequest ..).1,(plannedRequest ..).2,
    ← List.append_assoc]
  exact h

theorem Realizes.calls {cmds : List Harness.Call}
    (h : Realizes p r₀ requests (commands ++ commandBytes cmds) plan) :
    Realizes p r₀ requests commands (plan.prepend (Harness.written cmds)) := by
  unfold Realizes
  rw [Harness.Plan.prepend,(plannedCalls ..).1,(plannedCalls ..).2,← List.append_assoc]
  exact h

theorem Realizes.cut {cmds : List Harness.Call}
    (io : AvailableIO r₀ requests (commands ++ commandBytes cmds) net results)
    (rc : Harness.Exit) : Realizes p r₀ requests commands ⟨Harness.written cmds,rc⟩ := by
  have goal := (Realizes.halt p io rc).calls
  simpa only [Harness.Plan.prepend,Harness.halt,List.append_nil] using goal

end JobChannel.Controller.Slot2
