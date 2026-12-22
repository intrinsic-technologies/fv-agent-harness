import Harness.Proofs.Controller.PassageResult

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

def ReplaysBatch (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin p : Cpu a pages) (q : Ports) (keys : List Bytes) (n turn : Nat)
    (d requests commands net : Bytes) (work : Harness.Work) : Prop :=
  ∃ t r, Reaches p q t r ∧
    match work with
    | .stopped _ sent =>
      ∃ unused, AvailableIO r requests (commands ++ commandBytes sent) net unused
    | .finished records rest =>
      AvailableIO r requests (commands ++ commandBytes work.sent) net rest ∧
      Progress img ed cfg origin t keys n turn n (d ++ records.flatMap Harness.Record.json) []

theorem ReplaysBatch.push (record : Harness.Record)
    (into : Reaches p r₀ q r₁)
    (h : ReplaysBatch img ed cfg p₀ q r₁ keys n turn (d ++ record.json)
      requests (commands ++ rowBytes record) net work) :
    ReplaysBatch img ed cfg p₀ p r₀ keys n turn d requests commands net (work.push record) := by
  have eq : commands ++ commandBytes (work.push record).sent =
      (commands ++ rowBytes record) ++ commandBytes work.sent := by
    rw [Harness.Work.sent_push]
    simp only [rowBytes,commandBytes,List.flatMap_append,List.append_assoc]
  obtain ⟨t,r,go,done_⟩ := h
  refine ⟨t,r,into.join go,?_⟩
  cases work with
  | stopped rc sent =>
    obtain ⟨unused,ok⟩ := done_
    change commands ++ commandBytes (record.item.asCall.toList ++ sent) =
      (commands ++ rowBytes record) ++ commandBytes sent at eq
    exact ⟨unused,by rw [eq]; exact ok⟩
  | finished records rest =>
    obtain ⟨ok,progress⟩ := done_
    refine ⟨by rw [eq]; exact ok,?_⟩
    rw [List.flatMap_cons,← List.append_assoc]
    exact progress

theorem ReplaysBatch.cut (into : Reaches p r₀ q r₁)
    (io : AvailableIO r₁ requests (commands ++ call.frame.bytes) net results) (rc : Harness.Exit) :
    ReplaysBatch img ed cfg p₀ p r₀ keys n turn d requests commands net (.stopped rc [call]) := by
  have eq : commandBytes [call] = call.frame.bytes := by
    change call.frame.bytes ++ [] = _
    rw [List.append_nil]
  exact ⟨q,r₁,into,results,by rw [eq]; exact io⟩

end JobChannel.Controller.Slot2
