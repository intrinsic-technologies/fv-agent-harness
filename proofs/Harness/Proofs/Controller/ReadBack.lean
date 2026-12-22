import Harness.Proofs.Controller.Fed
import Harness.Proofs.Controller.PlanLocal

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
variable {slot : Nat} {extra : List Signal}

structure ReadBack (pipe : Harness.Pipe) (s t : X86.State σ) (v : Word) (raw : Bytes) : Prop where
  returned : Resumes pipe s t v
  count : raw.length = copied s v
  bytes : Resident t.external (gpr s 6) raw
  memory : Binary.Change s t (gpr s 6).toNat ((gpr s 6).toNat + raw.length)

def Fits (origin : X86.State σ) (x : Word) (n : Nat) :=
  stackPtr origin = driveSP - 8 ∧ x.toNat + n ≤ (driveSP - 16).toNat

theorem ReadBack.copy (h : ReadBack pipe s t v raw)
    (req : Request origin pipe x s d data) (read : pipe.writes = false)
    (fits : Fits origin x (d.length+data.length)) :
    CopyReply origin pipe x d.length data.length s t v raw := by
  have len : raw.length ≤ data.length := by
    rw [h.count,req.trap.copied]; exact delta_bound _ _
  have top := fits.2
  have end_ := (driveSP - 16).isLt
  have ch := h.memory
  rw [req.trap.regs.buf,bumpNat (by omega)] at ch
  refine ⟨⟨h.returned,?_,?_,fun _ => h.bytes⟩,by rw [read]; exact ch⟩
  · intro a loc
    have bounds : (driveSP - 16).toNat ≤ a.toNat ∧ a.toNat+8 ≤ 2^64 := by
      rcases loc with rfl|rfl
      · rw [pushAddr,fits.1]; decide
      · rw [fits.1]; decide
    refine ⟨ch.read ?_,Dispatch.upperLoad ch (by omega) bounds.2⟩
    rcases loc with rfl|rfl
    · exact req.frame.pop
    · exact req.frame.ret
  · intro i lt
    rw [read] at lt
    simp only [Bool.false_eq_true,↓reduceIte] at lt
    apply ch.other
    left
    rw [bumpNat (by omega)]
    omega

theorem readBack (req : Request origin pipe x s d data) (read : pipe.writes = false)
    (fits : Fits origin x (d.length+data.length))
    (h : CopyReply origin pipe x d.length data.length s t v (data.take (copied s v))) :
    ReadBack pipe s t v (data.take (copied s v)) := by
  have top := fits.2
  have end_ := (driveSP - 16).isLt
  have ch := h.copy
  rw [read] at ch
  refine ⟨h.reply.resume,?_,h.reply.copy read,?_⟩
  · rw [List.length_take,req.trap.copied,Nat.min_eq_left (delta_bound ..)]
  · rw [req.trap.regs.buf,bumpNat (by omega)]
    exact ch

end Inbox

end JobChannel.Controller
