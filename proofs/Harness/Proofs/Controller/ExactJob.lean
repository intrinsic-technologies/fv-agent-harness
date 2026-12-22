import Harness.Proofs.Controller.PassageLoop
import Harness.Proofs.Controller.Observed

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

def CanObserve (p : Cpu a pages) (net results : Bytes) (plan : Harness.Plan) : Prop :=
  ∃ rs t last re ce, Passage p (Ports.initial net results rs) t last ∧
    last.schedule = [] ∧
    Dispatch.observe .request last.request re = planned .request plan.writes ∧
    Dispatch.observe .command last.command ce = planned .command plan.writes

theorem Realizes.observeAll (h : Realizes p (Ports.initial net results []) [] [] plan) :
    CanObserve p net results plan := by
  obtain ⟨t,r,⟨rs,path⟩,⟨re,r₁,_,eq₁⟩,⟨ce,r₂,_,eq₂⟩⟩ := h
  refine ⟨rs ++ [],t,r.load [],re,ce,path [],rfl,?_,?_⟩
  · change Dispatch.observe .request r.request re = _
    rw [Dispatch.observe,eq₁]; rfl
  · change Dispatch.observe .command r.command ce = _
    rw [Dispatch.observe,eq₂]; rfl

structure ExactOutputs (p : Cpu a pages) (cfg : Harness.Config) (net results : Bytes) : Prop where
  possible : CanObserve p net results (Harness.agent cfg net results)
  all : ∀ rs last, Dispatch.Trace last p (Ports.initial net results rs) →
    PlanBound last [] [] (Harness.agent cfg net results)

def ExactPlan (a : Home) (ed : Edition) (seed : Ram) : Prop :=
  let initial := start a (Built.image ed) ed seed
  ∃ n, (∃ t, Steps initial t n) ∧ ∀ t, Steps initial t n →
    ∀ net results, ExactOutputs t (owner ed) net results

theorem exactPlan (a : Home) (ed : Edition) (seed : Ram) : ExactPlan a ed seed := by
  obtain ⟨p,q,main,send,n,run⟩ := (ready a seed (Built.file ed)).toSend
  have stage := firstSending main send
  refine ⟨n,⟨q,run⟩,?_⟩
  intro t path net results
  obtain rfl := fixedSteps run path
  refine ⟨?_,?_⟩
  · exact (entireLoop (controllerCode ed) p Harness.requestAllowance (Budget.initial stage.requestSize) stage
      (availableIO net results)).observeAll
  · intro rs last trace
    exact turnLoop (controllerCode ed) (rejectsMalformed (Built.parser ed) (Built.utf ed))
      p last Harness.requestAllowance (Budget.initial stage.requestSize) stage (syncedInitial net results rs) trace

end JobChannel.Controller.Slot2
