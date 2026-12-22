import Harness.Proofs.Controller.TransferRoom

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

structure CopyReply (origin : X86.State σ) (pipe : Harness.Pipe) (x : Word) (off left : Nat)
    (s t : X86.State σ) (v : Word) (chunk : Bytes) : Prop where
  reply : CoreTransfer.Reply origin pipe x off left s t v chunk
  copy : Binary.Change s t (x.toNat+off)
    (x.toNat+off + if pipe.writes then 0 else chunk.length)

abbrev Session (origin : X86.State σ) (pipe : Harness.Pipe) (x : Word) :=
  ExecutionBy origin (CopyReply origin pipe x)

theorem sessionBase (e : Session origin pipe x s d data rs z) :
    CoreTransfer.Execution origin pipe x s d data rs z := by
  induction e with
  | cpu user before step _ ih => exact .cpu user before step ih
  | ret pc => exact .ret pc
  | wait call => exact .wait call
  | park call _ ih => exact .park call ih
  | reply call kernel _ ih => exact .reply call kernel.reply ih

theorem CopyReply.effect (r : CopyReply origin pipe x i j s t v d)
    (bounds : pipe.writes = false → lo ≤ x.toNat+i ∧ x.toNat+i+d.length ≤ hi) :
    Binary.Change s t lo hi := by
  have c := r.copy
  cases h : pipe.writes with
  | false =>
    rw [h] at c
    exact c.expand (bounds h).1 (bounds h).2
  | true =>
    rw [h] at c
    exact ⟨c.rights,fun y _ => c.other _ (by simp only [↓reduceIte,Nat.add_zero]; omega)⟩

theorem sessionChange [Separate σ] (run : CoreTransfer.Checked origin pipe x s d data rs out)
    (caller : CoreTransfer.Caller origin) (room : Bank origin 1 vs)
    (stack : lo ≤ (pushAddr origin).toNat ∧ (stackPtr origin).toNat ≤ hi)
    (buf : pipe.writes = false → lo ≤ x.toNat ∧ x.toNat + d.length + data.length ≤ hi)
    (e : Session origin pipe x s d data rs z) :
    Binary.Change s z.state lo hi := by
  induction run with
  | @user s t _ _ _ _ _ block _ ih =>
    have first : Binary.Change s t lo hi := by
      rcases block.effect with eq | ⟨rfl,mem⟩
      · exact Binary.Change.still eq
      · exact (spillChange room mem).expand stack.1 stack.2
    exact first.then (ih buf (block.path.consume caller e))
  | complete exit _ | failed exit _ =>
    rw [e.exit caller exit.rip]
    exact .still rfl
  | waiting call =>
    rw [e.idle caller call.trap.pc_is_call]
    exact .still rfl
  | park call _ ih => exact ih buf (e.parked caller call.trap.pc_is_call)
  | reply call amount _ ih =>
    obtain ⟨t,kernel,tail⟩ := e.resumed caller call.trap
    rw [← amount] at kernel tail
    refine (kernel.effect ?_).then (ih t kernel.reply ?_ tail)
    · intro h
      obtain ⟨left,right⟩ := buf h
      rw [List.length_take]
      omega
    · intro h
      obtain ⟨left,right⟩ := buf h
      rw [List.length_append,List.length_take,List.length_drop]
      omega

end JobChannel.Controller
