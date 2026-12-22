import Harness.Spec.Controller.PipeEvent
import Harness.Proofs.Controller.CopyStep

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

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
open _root_.JobChannel.Harness.Traffic _root_.JobChannel.Harness.Traffic.Atomic
variable {c c' c₀ : Harness.Traffic.Channel} {seen input rest : Bytes} {ring : Harness.Ring}

inductive Intake (origin : X86.State σ) (pipe : Harness.Pipe) (f : Harness.Isolation.Flow) (x : Word) :
    X86.State σ → Bytes → Bytes → List Signal → Stop σ →
      Harness.Traffic.Channel → Harness.Traffic.Channel → Prop where
  | cpu {s t : X86.State σ} {d data : Bytes} {rs : List Signal} {z : Stop σ}
      {c c' : Harness.Traffic.Channel}
      (user : ¬ TrapPc s.RIP) (before : s.RIP ≠ stackTop origin) (step : stepTo s t)
      (tail : Intake origin pipe f x t d data rs z c c') : Intake origin pipe f x s d data rs z c c'
  | ret {s : X86.State σ} {d data : Bytes} {rs : List Signal}
      {c : Harness.Traffic.Channel}
      (pc : s.RIP = stackTop origin) : Intake origin pipe f x s d data rs ⟨s,d,data,rs,true⟩ c c
  | wait {s : X86.State σ} {d data : Bytes}
      {c : Harness.Traffic.Channel}
      (atCall : TrapPc s.RIP) : Intake origin pipe f x s d data [] ⟨s,d,data,[],false⟩ c c
  | park {s : X86.State σ} {d data : Bytes} {rs : List Signal} {z : Stop σ}
      {c c' : Harness.Traffic.Channel}
      (atCall : TrapPc s.RIP) (tail : Intake origin pipe f x s d data rs z c c') :
      Intake origin pipe f x s d data (.park :: rs) z c c'
  | reply {s t : X86.State σ} {d data : Bytes} {rs : List Signal} {z : Stop σ}
      {c c' c₀ : Harness.Traffic.Channel} {v : Word}
      (atCall : TrapPc s.RIP)
      (kernel : CopyReply origin pipe x d.length data.length s t v (data.take (copied s v)))
      (ring : Inbox.Event f c (gpr s 7).toNat (gpr s 2).toNat (data.take (copied s v)) c₀)
      (tail : Intake origin pipe f x t (d ++ data.take (copied s v)) (data.drop (copied s v)) rs z c₀ c') :
      Intake origin pipe f x s d data (.reply v :: rs) z c c'

variable {f : Harness.Isolation.Flow}

theorem Intake.session (e : Intake origin pipe f x s d data rs z c c') :
    Session origin pipe x s d data rs z := by
  induction e with
  | cpu user before step _ ih => exact .cpu user before step ih
  | ret pc => exact .ret pc
  | wait call => exact .wait call
  | park call _ ih => exact .park call ih
  | reply call kernel _ _ ih => exact .reply call kernel ih

theorem Intake.account (e : Intake origin pipe f x s d data rs z c c')
    (ok : Valid input c) (pos : c.received = seen ++ d) :
    Valid input c' ∧ c'.received = seen ++ z.sent := by
  induction e with
  | cpu _ _ _ _ ih | park _ _ ih => exact ih ok pos
  | ret | wait => exact ⟨ok,pos⟩
  | reply _ _ commit _ ih =>
    obtain ⟨next,eq⟩ := commit.next ok
    exact ih next (by rw [eq,pos,List.append_assoc])

theorem Intake.before (h : Intake origin pipe f x t d data rs z c c') (path : Path s t n)
    (owner : CoreTransfer.Caller origin) : Intake origin pipe f x s d data rs z c c' := by
  induction path with
  | nil => exact h
  | cons cpu _ ih =>
    obtain ⟨user,before⟩ := internalSafe owner cpu
    exact .cpu user before cpu.step (ih h)

end JobChannel.Controller
