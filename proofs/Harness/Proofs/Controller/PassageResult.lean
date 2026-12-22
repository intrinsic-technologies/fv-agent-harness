import Harness.Proofs.Controller.PassageTool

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

theorem entireResult (io : AvailableIO r₀ requests commands net results)
    (start : ReadStart img p₀ p n turn idx) (f : Program img ed)
    (text : utfCode.found img) (old : Saved p₀ w) (call : Harness.Call)
    (parsed : Harness.parse .result results = .got frame rest)
    (valid : Harness.text frame.body = true) :
    ∃ t r, Reaches p r₀ t r ∧ AvailableIO r requests commands net rest ∧
      At img t 0x2da driveSP ∧ Current p₀ t n turn idx ∧ ToRender t idx (.call call frame) := by
  obtain ⟨good,eq⟩ := Harness.parse_exact parsed
  have ok : (frame.tag = 0x80 ∨ frame.tag = 0x81) ∧ frame.body.length ≤ Harness.resultMax :=
    of_decide_eq_true good
  let r : ReplyHead := ⟨frame.tag,frame.body.length,Nat.lt_of_le_of_lt ok.2 (by decide)⟩
  have accept : acceptsResult r := ok
  rw [eq,Harness.Frame.bytes,List.append_assoc] at io
  obtain ⟨u,a,offer,h⟩ := resultOffer start f r
  obtain ⟨v,r₁,first,io₁,ret,head⟩ := inboundResult (data := r.bytes)
    (rest := frame.body ++ rest) io offer (by rw [r.length]; decide)
  have second := resultPayload ret.point f (h.resume ret) old ret.rc head
    (data := frame.body) (fun _ => rfl)
  rw [ite_eq_left accept] at second
  obtain ⟨b,y,payload,h',size⟩ := second
  have range : resultAddr.toNat ≤ resultAddr.toNat ∧
      resultAddr.toNat + frame.body.length ≤ headerEnd :=
    ⟨Nat.le_refl _,Nat.le_trans (Nat.add_le_add_left ok.2 _) (by decide)⟩
  obtain ⟨m,r₂,second,io₂,back,raw⟩ := inboundResult io₁ payload range
  have next := finishResult back.point f text (h'.resume back) old back.rc
    ((back.kept 15 (by decide)).trans size) ⟨ok.2,fun _ => raw⟩ call r.tag
  rw [valid] at next
  obtain ⟨t,point,go,cur,args⟩ := next
  exact ⟨t,r₂,(first.join second).after go,io₂,point,cur,args⟩

end JobChannel.Controller.Slot2
