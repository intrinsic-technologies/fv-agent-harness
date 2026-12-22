import Harness.Proofs.Controller.Fed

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

theorem feedPipe {f : Harness.Isolation.Flow} {slot : Nat} (lane : Inbox.Lane pipe f slot)
    (run : Runs origin pipe x s d data rs out) (caller : CoreTransfer.Caller origin)
    (e : Session origin pipe x s d data rs z) (vac : Vacant ring) (rest seen : Bytes) :
    ∃ r, Vacant r ∧ Intake origin pipe f x s d data rs z (state ring (data ++ rest) (seen ++ d))
      (state r (z.pending ++ rest) (seen ++ z.sent)) := by
  induction run generalizing ring with
  | user path _ ih =>
    obtain ⟨r,empty,h⟩ := ih (path.consume caller e) vac
    exact ⟨r,empty,h.before path caller⟩
  | complete exit _ | failed exit _ =>
    rw [e.exit caller exit.rip]
    exact ⟨ring,vac,.ret exit.rip⟩
  | waiting call =>
    rw [e.idle caller call.trap.pc_is_call]
    exact ⟨ring,vac,.wait call.trap.pc_is_call⟩
  | park call _ ih =>
    obtain ⟨r,empty,h⟩ := ih (e.parked caller call.trap.pc_is_call) vac
    exact ⟨r,empty,.park call.trap.pc_is_call h⟩
  | @reply s d b rs out v n call amount _ ih =>
    obtain ⟨u,reply,tail⟩ := e.resumed caller call.trap
    rw [←amount] at reply tail
    have cap : Harness.count b ≤ Harness.chunkMax := Nat.min_le_right _ _
    have limit : n ≤ Harness.count b := by
      rw [amount,delta]
      split
      · rename_i valid
        exact (of_decide_eq_true valid).2
      · exact Nat.zero_le _
    have len : (b.take n).length ≤ Harness.count b :=
      Nat.le_trans (List.length_take_le _ _) limit
    obtain ⟨r,empty,read⟩ := lane.commit (seen := seen ++ d) (rest := b.drop n ++ rest) vac len cap
    rw [←List.append_assoc,List.take_append_drop,List.append_assoc] at read
    obtain ⟨r',last,more⟩ := ih u reply.reply tail empty
    refine ⟨r',last,.reply (t := u) (c₀ := state r (b.drop n ++ rest)
      (seen ++ (d ++ b.take n))) call.trap.pc_is_call ?_ ?_ ?_⟩
    · rw [call.trap.copied,←amount]; exact reply
    · have small : Harness.count b < 2^64 := Nat.lt_of_le_of_lt cap (by decide)
      rw [call.trap.copied,←amount,call.trap.regs.fd,call.trap.amount,BitVec.toNat_ofNat,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
      cases lane <;> exact read
    · rw [call.trap.copied,←amount]; exact more

end JobChannel.Controller
