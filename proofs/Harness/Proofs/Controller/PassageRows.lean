import Harness.Proofs.Controller.PassageBatch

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

theorem entireBatch (io : AvailableIO r₀ requests commands net results)
    (progress : Progress img ed cfg p₀ p keys n turn idx d items)
    (f : Program img ed) (text : utfCode.found img) :
    ReplaysBatch img ed cfg p₀ p r₀ keys n turn d requests commands net
      (Harness.serve items results) := by
  induction items generalizing p r₀ commands results idx d with
  | nil =>
    have size := progress.size
    rw [List.length_nil,Nat.add_zero] at size
    subst idx
    refine ⟨p,r₀,.refl _ _,?_,?_⟩
    · change AvailableIO r₀ requests (commands ++ []) net results
      rw [List.append_nil]; exact io
    · rw [List.flatMap_nil,List.append_nil]; exact progress
  | cons item items ih =>
    cases item with
    | message b =>
      obtain ⟨t,go,next⟩ := progress.message f.writers
      rw [Harness.serve]
      apply ReplaysBatch.push _ (Reaches.cpu go.forget r₀)
      have eq : rowBytes (.message b) = [] := rfl
      rw [eq,List.append_nil]
      exact ih io next
    | call c =>
      obtain ⟨_,_,row⟩ := progress.first
      obtain ⟨v,r₁,first,io₁,start⟩ := entireCommand io progress.atItem f progress.context.saved
        progress.index row
      rw [Harness.serve]
      cases parsed : Harness.parse .result results with
      | partialFrame | invalid => exact .cut first io₁ _
      | got frame rest =>
        dsimp only
        by_cases valid : Harness.text frame.body = true
        case neg =>
          rw [ite_eq_right valid]
          exact .cut first io₁ _
        rw [ite_eq_left valid]
        obtain ⟨t,r₂,second,io₂,point,cur,args⟩ :=
          entireResult io₁ start f text progress.context.saved c parsed valid
        have good : (Harness.Record.call c frame).good := ⟨(Harness.parse_exact parsed).1,valid⟩
        obtain ⟨u,go,next⟩ := Progress.append (record := .call c frame) progress f.writers good
          point cur.memory cur.index args
        apply ReplaysBatch.push _ ((first.join second).after go.forget)
        have eq : rowBytes (.call c frame) = c.frame.bytes := by
          change c.frame.bytes ++ [] = _
          rw [List.append_nil]
        rw [eq]
        exact ih io₂ next

end JobChannel.Controller.Slot2
