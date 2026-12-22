import Harness.Spec.Controller.Outbox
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

namespace Outbox
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
open _root_.JobChannel.Harness.Traffic
variable {c c' c₀ : Harness.Traffic.Channel} {seen input rest : Bytes} {ring : Harness.Ring}
open _root_.JobChannel.Harness.Isolation
variable {f : Flow} {sent offered : Bytes} {fd : Nat}

inductive Event (f : Flow) (s : X86.State σ) (v : Word) :
    Harness.Traffic.Channel → Harness.Traffic.Channel → Prop where
  | none (c : Harness.Traffic.Channel) (zero : copied s v = 0) : Event f s v c c
  | write {c : Harness.Traffic.Channel} (xs : List Attempt) (block : Bytes)
      (len : block.length = (gpr s 2).toNat) (src : Resident s.external (gpr s 6) block)
      (amount : (put f (xs.foldl (act f) c) (gpr s 7).toNat (gpr s 2).toNat block).remaining.length
        + copied s v = block.length) :
      Event f s v c (release (put f (xs.foldl (act f) c) (gpr s 7).toNat (gpr s 2).toNat block))

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem sameBytes (h : Resident s.external x d) (k : Resident s.external x data)
    (len : d.length = data.length) : d = data := by
  apply List.ext_getElem len
  intro i hi hj
  exact Option.some.inj ((h i hi).symm.trans (k i hj))

theorem Event.next (e : Event f s v c c') (ready : Outbox.Ready sent c)
    (r : Request origin pipe x s d data) (writes : pipe.writes = true) :
    Outbox.Ready (sent ++ data.take (copied s v)) c' := by
  cases e with
  | none zero => simpa only [zero,List.take_zero,List.append_nil] using ready
  | write xs block len src amount =>
    have count : (gpr s 2).toNat = Harness.count data := by
      have le := (Harness.count_bounds r.trap.live).2.1
      rw [r.trap.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have le : (gpr s 2).toNat ≤ data.length := by
      rw [count]; exact (Harness.count_bounds r.trap.live).2.2
    have eq := sameBytes src (r.offer writes) (by rw [List.length_take,Nat.min_eq_left le,len])
    have step := (ready.after f xs).put f _ _ block amount
    have bound : copied s v ≤ (gpr s 2).toNat := by unfold copied; split <;> omega
    have cut : block.take (copied s v) = data.take (copied s v) := by
      rw [eq,List.take_take,Nat.min_eq_left bound]
    rw [cut] at step
    exact step

structure WriteBack (pipe : Harness.Pipe) (s t : X86.State σ) (v : Word) : Prop where
  returned : Resumes pipe s t v
  memory : Binary.Change s t 0 0

theorem WriteBack.copy (h : WriteBack pipe s t v) (r : Request origin pipe x s d data)
    (writes : pipe.writes = true) :
    CopyReply origin pipe x d.length data.length s t v raw := by
  have same := fun i => h.memory.other i (.inr (Nat.zero_le _))
  refine ⟨⟨h.returned,?_,fun _ _ => same _,fun read => (by rw [writes] at read; contradiction)⟩,
    h.memory.rights,fun i _ => same i⟩
  intro a loc
  refine ⟨h.memory.read ?_,?_⟩
  · rcases loc with rfl | rfl
    · exact r.frame.pop
    · exact r.frame.ret
  · apply memLoad_congr
    intro i _
    unfold memByte
    rw [same]

end Outbox

end JobChannel.Controller
