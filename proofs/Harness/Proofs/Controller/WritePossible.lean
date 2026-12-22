import Harness.Proofs.Controller.Flushed
import Harness.Proofs.SpecSupport.Controller.OutboxLane
import Harness.Proofs.Controller.Index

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
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
variable {slot : Nat} {extra : List Signal}

open _root_.JobChannel.Harness.Traffic.Atomic

omit [Bindings] in
theorem fullCount (live : data ≠ []) :
    delta (word (Harness.count data)) data = Harness.count data := by
  obtain ⟨pos,hi,_⟩ := Harness.count_bounds live
  have signed : (word (Harness.count data)).toInt = (Harness.count data : Int) := by
    rw [BitVec.toInt_eq_toNat_cond,natWord (by omega),ite_eq_left (by omega)]
  unfold delta CoreTransfer.valid
  simp [signed,pos]

theorem WriteBack.ofCopy (h : CopyReply origin pipe x i j s t v data)
    (writes : pipe.writes = true) : WriteBack pipe s t v := by
  have m := h.copy
  rw [writes,ite_eq_left rfl] at m
  exact ⟨h.reply.resume,m.rights,fun k _ => m.other k (by omega)⟩

theorem Event.possible (lane : Lane pipe f slot) (e : Drainable f c sent)
    (r : Request origin pipe x s d data) :
    ∃ c', Event f s (word (Harness.count data)) c c' ∧
      Drainable f c' (sent ++ data.take (Harness.count data)) := by
  obtain ⟨xs,ring,empty,eq⟩ := e
  let b := data.take (Harness.count data)
  obtain ⟨pos,hi,le⟩ := Harness.count_bounds r.trap.live
  have len : b.length = Harness.count data := by unfold b; rw [List.length_take,Nat.min_eq_left le]
  have fd : (gpr s 7).toNat = pipe.fd := by
    rw [r.trap.regs.fd]; cases pipe <;> rfl
  have size : (gpr s 2).toNat = b.length := by
    rw [len,r.trap.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have src : Resident s.external (gpr s 6) b := by
    have offered := r.offer lane.writes
    rw [size,len] at offered
    exact offered
  have fit : Good b := by rw [Good,len]; exact ⟨pos,hi⟩
  have sentBlock : Outbox.put f (xs.foldl (act f) c) (gpr s 7).toNat (gpr s 2).toNat b =
      state (ring.store b) [] sent := by rw [eq,fd,size]; exact lane.enqueue empty fit
  have event := Event.write (f := f) (s := s) (c := c) (v := word (Harness.count data))
    xs b size.symm src (by rw [sentBlock,r.trap.copied,fullCount r.trap.live,len]; exact Nat.zero_add _)
  rw [sentBlock] at event
  exact ⟨_,event,lane.drain empty fit⟩

end Outbox

end JobChannel.Controller
