import Harness.Proofs.Transfer.Execution

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable [DataModel σ]
variable {origin : X86.State σ} {p : Pipe} {a : Word} {d b : Bytes} {rs : List Signal}
variable {z : Stop σ} {out : Transfer}

structure Agrees (origin : X86.State σ) (p : Pipe) (a : Word)
    (d : Bytes) (out : Transfer) (z : Stop σ) : Prop where
  sent : z.sent = d ++ out.sent
  pending : z.pending = out.pending
  unused : z.unused.map Signal.outcome = out.rest
  bytes : Resident z.state.external a z.sent
  endState : match out.status with
    | .complete => z.returned = true ∧ Returned origin z.state 0
    | .failed => z.returned = true ∧ Returned origin z.state 2
    | .waiting => z.returned = false ∧ Request origin p a z.state z.sent z.pending

theorem Runs.sound (h : Runs origin p a s d b rs out) (c : Caller origin)
    (e : Execution origin p a s d b rs z) : Agrees origin p a d out z := by
  induction h with
  | user path _ ih => exact ih (path.consume c e)
  | complete exit data =>
    rw [e.exit c exit.rip]
    exact ⟨(List.append_nil _).symm,rfl,rfl,data,rfl,exit⟩
  | failed exit data =>
    rw [e.exit c exit.rip]
    exact ⟨(List.append_nil _).symm,rfl,rfl,data,rfl,exit⟩
  | waiting call =>
    rw [e.idle c call.trap.pc_is_call]
    exact ⟨(List.append_nil _).symm,rfl,rfl,call.content.so_far,rfl,call⟩
  | park call _ ih => exact ih (e.parked c call.trap.pc_is_call)
  | reply call amount _ ih =>
    obtain ⟨t,kernel,tail⟩ := e.resumed c call.trap
    rw [← amount] at kernel tail
    have next := ih t kernel tail
    exact ⟨next.sent.trans (List.append_assoc ..),next.pending,next.unused,next.bytes,next.endState⟩

variable [StackModel σ]

theorem from_elf {img : ByteArray}
    (image : EntryImage img) (mapped : Mapped img s) (bytes : installed img)
    (ready : ReadyToStep s) (pos : s.RIP = pc 0) (wide : 0x100100000 ≤ memoryLimit σ)
    (caller : Caller s) (room : StackSpace s) (args : Inputs p s a b)
    (buf : p.writes = true → Resident s.external a b ∧
      Resident (memStore s.external (pushAddr s) (gpr s 5)) a b)
    (e : Execution s p a s [] b rs z) :
    Agrees s p a [] (transfer b (rs.map Signal.outcome)) z ∧
      z.sent ++ z.pending = b ∧ (z.returned = true → gpr z.state 0 = 0 → z.sent = b) := by
  have h := (transfer_correct (from_image image mapped bytes ready pos wide)
    room args buf rs).sound caller e
  have partition := transfer_partition b (rs.map Signal.outcome)
  refine ⟨h,by rw [h.sent,h.pending,List.nil_append,partition.1],?_⟩
  intro returned ok
  have fin := h.endState
  split at fin
  · next complete =>
    rw [h.sent,List.nil_append]
    exact (transfer_prefix ..).2 complete
  · have no := fin.2.value
    rw [ok] at no
    contradiction
  · simp [returned] at fin

end JobChannel.CoreTransfer
