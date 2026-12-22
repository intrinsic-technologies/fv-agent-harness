import Harness.Proofs.Controller.PassageContinue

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

theorem entireLoop (code : ControllerCode img ed) (origin : Cpu a pages) (fuel : Nat) :
    Productive img ed cfg origin fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s q turn h requests commands net results b start io
    rw [b.core start.requestSize]
    apply Realizes.request
    obtain ⟨p,r,go,ready,wait⟩ := entireRequest io start code.main
    apply Realizes.prepend _ go
    cases got : Harness.parse .reply net with
    | partialFrame | invalid =>
      rw [Harness.afterReply,got]
      exact .halt p ready _
    | got frame tail =>
      have header : (frame.tag = 0x11 ∧ JobChannel.fits replyMax frame.body.length) ∨
          (frame.tag = 0x12 ∧ frame.body.length = 0) :=
        of_decide_eq_true (Harness.parse_exact got).1
      rcases header with normal | failed
      · have eq : frame = Harness.Frame.reply frame.body := by
          rw [Harness.Frame.reply,← normal.1]
        cases valid : Harness.validate (Harness.prior h) frame.body with
        | none =>
          rw [Harness.no_commands_on_rejection cfg h turn net results _ frame tail got
            (by rw [normal.1]; decide) valid]
          exact .halt p ready _
        | some items =>
          rw [eq] at got
          exact entireTurn ready wait b code got valid (ih _ b.less)
      · rw [Harness.afterReply,got]
        dsimp only
        rw [ite_eq_left failed.1]
        exact .halt p ready _

end JobChannel.Controller.Slot2
