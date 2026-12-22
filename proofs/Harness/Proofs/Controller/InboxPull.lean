import Harness.Proofs.Controller.ReadBack

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Inbox
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
open _root_.JobChannel.Harness.Traffic
variable {c c' c₀ : Harness.Traffic.Channel} {seen input rest : Bytes} {ring : Harness.Ring}
open _root_.JobChannel.Harness.Isolation
variable {f : Flow} {sent offered : Bytes} {fd : Nat}
variable {w : X86.State σ} {unused : List Signal} {back : Bool}

inductive Pull (origin : X86.State σ) (pipe : Harness.Pipe) (f : Flow) :
    X86.State σ → List Signal → X86.State σ → List Signal → Bool →
      Harness.Traffic.Channel → Harness.Traffic.Channel → Prop where
  | cpu {s t w : X86.State σ} {rs unused : List Signal} {back : Bool}
      {c c' : Harness.Traffic.Channel} (user : ¬ TrapPc s.RIP) (before : s.RIP ≠ stackTop origin)
      (step : stepTo s t) (tail : Pull origin pipe f t rs w unused back c c') :
      Pull origin pipe f s rs w unused back c c'
  | ret {s : X86.State σ} {rs : List Signal} {c : Harness.Traffic.Channel}
      (pc : s.RIP = stackTop origin) : Pull origin pipe f s rs s rs true c c
  | wait {s : X86.State σ} {c : Harness.Traffic.Channel}
      (atCall : TrapPc s.RIP) : Pull origin pipe f s [] s [] false c c
  | park {s w : X86.State σ} {rs unused : List Signal} {back : Bool}
      {c c' : Harness.Traffic.Channel} (atCall : TrapPc s.RIP)
      (tail : Pull origin pipe f s rs w unused back c c') :
      Pull origin pipe f s (.park :: rs) w unused back c c'
  | reply {s t w : X86.State σ} {rs unused : List Signal} {back : Bool}
      {c c₀ c' : Harness.Traffic.Channel} {v : Word} (atCall : TrapPc s.RIP)
      {raw : Bytes} (kernel : ReadBack pipe s t v raw)
      (step : Event f c (gpr s 7).toNat (gpr s 2).toNat raw c₀)
      (tail : Pull origin pipe f t rs w unused back c₀ c') :
      Pull origin pipe f s (.reply v :: rs) w unused back c c'

theorem Pull.consume (e : Pull origin pipe f s rs w unused back c c')
    (caller : CoreTransfer.Caller origin) (h : Path s t n) :
    Pull origin pipe f t rs w unused back c c' := by
  induction h with
  | nil => exact e
  | cons localStep _ ih =>
    have ok := internalSafe caller localStep
    cases e with
    | cpu _ _ step tail => exact ih (CoreTransfer.deterministic step localStep.step ▸ tail)
    | ret pc => exact (ok.2 pc).elim
    | wait atCall | park atCall _ | reply atCall _ _ _ => exact (ok.1 atCall).elim

theorem Pull.before (e : Pull origin pipe f t rs w unused back c c')
    (caller : CoreTransfer.Caller origin) (h : Path s t n) :
    Pull origin pipe f s rs w unused back c c' := by
  induction h with
  | nil => exact e
  | cons cpu _ ih =>
    obtain ⟨user,before⟩ := internalSafe caller cpu
    exact .cpu user before cpu.step (ih e)

theorem Pull.returned (e : Pull origin pipe f s rs w unused back c c')
    (caller : CoreTransfer.Caller origin) (pc : s.RIP = stackTop origin) :
    w = s ∧ unused = rs ∧ back = true ∧ c' = c := by
  cases e with
  | ret => exact ⟨rfl,rfl,rfl,rfl⟩
  | cpu _ before _ _ => exact (before pc).elim
  | wait atCall | park atCall _ | reply atCall _ _ _ => exact (atReturn caller pc atCall).elim

end Inbox

end JobChannel.Controller
