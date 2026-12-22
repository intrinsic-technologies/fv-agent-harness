import Harness.Proofs.ProcessCoreTransferSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore.Transfer
open X86 X86.Machine X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Controller JobChannel.Gate JobChannel.CoreTransfer
open _root_.JobChannel.Harness (Pipe)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {origin s t : CPU} {d : Pipe} {x v : Word} {pre b xs : Bytes} {len : Nat}

def Block (origin : CPU) (d : Pipe) (x : Word) (len : Nat) (s : CPU) : Prop :=
  ∃ t m, Path s t m ∧ (t.RIP = stackTop origin ∨
    ∃ pre b : Bytes, pre.length + b.length = len ∧ Request origin d x t pre b)

theorem block_of_script {rs : List Signal} {out : Harness.Transfer}
    (run : Runs origin d x s pre b rs out) (empty : rs = []) :
    Block origin d x (pre.length + b.length) s := by
  induction run with
  | user path _ ih =>
    obtain ⟨t,m,tail,stop⟩ := ih empty
    exact ⟨t,_,path.append tail,stop⟩
  | complete exit _ | failed exit _ => exact ⟨_,_,.nil _,.inl exit.rip⟩
  | waiting req => exact ⟨_,_,.nil _,.inr ⟨_,_,rfl,req⟩⟩
  | park | reply => contradiction

private theorem input (req : Request origin d x s pre b) (rd : d.writes = false)
    (eq : xs.length = b.length) : Request origin d x s pre xs := by
  have trap := req.trap
  refine request ⟨trap.here,by rw [eq]; exact trap.regs,by rw [eq]; exact trap.size,
    List.length_pos_iff.mp (by rw [eq]; exact List.length_pos_iff.mpr trap.live),
    trap.number,?_⟩ req.frame ?_
  · rw [trap.amount,Harness.count,Harness.count,eq]
  · simpa only [Content,rd,Bool.false_eq_true,↓reduceIte] using req.content

private theorem read_reply (req : Request origin d x s pre b)
    (rd : d.writes = false) (h : Inbox.ReadBack d s t v xs)
    (sp : Window.Span Slot2.pages x.toNat (pre.length + b.length))
    (apart : Virtual.Separate origin x (pre.length + b.length)) :
    Reply origin d x pre.length b.length s t v xs := by
  have limit : xs.length ≤ b.length := by
    rw [h.count,req.trap.copied]
    exact delta_bound _ _
  have change := h.memory
  rw [req.trap.regs.buf,Window.advanced sp (by omega)] at change
  refine ⟨h.returned,?_,?_,fun _ => h.bytes⟩
  · intro a loc
    refine ⟨change.read (loc.elim (fun e => e.symm ▸ req.frame.pop)
      (fun e => e.symm ▸ req.frame.ret)),?_⟩
    apply memLoad_congr
    intro j hj
    have away : (bump a j).toNat < x.toNat + pre.length ∨
        x.toNat + pre.length + xs.length ≤ (bump a j).toNat := by
      apply Classical.byContradiction
      intro no
      let i := (bump a j).toNat - x.toNat
      have bound : i < pre.length + b.length := by unfold i; omega
      apply apart.stack i bound a loc j hj
      apply BitVec.eq_of_toNat_eq
      rw [Window.advanced sp (Nat.le_of_lt bound)]
      unfold i
      omega
    exact congrArg (fun o : Option UInt8 => o.getD 0) (change.other _ away)
  · intro i hi
    simp only [rd,Bool.false_eq_true,↓reduceIte] at hi
    apply change.other
    left
    rw [Window.advanced sp (by omega)]
    omega

private theorem adjusted (req : Request origin d x s pre b)
    (sp : Window.Span Slot2.pages x.toNat (pre.length + b.length))
    (sep : d.writes = false → Virtual.Separate origin x (pre.length + b.length))
    (resp : Core.Return d s t v xs) :
    ∃ b' : Bytes, b'.length = b.length ∧ Request origin d x s pre b' ∧
      Reply origin d x pre.length b'.length s t v (b'.take (copied s v)) := by
  cases resp with
  | send wr h _ => exact ⟨b,rfl,req,(h.copy req wr).reply⟩
  | take rd h _ =>
    have limit : xs.length ≤ b.length := by
      rw [h.count,req.trap.copied]
      exact delta_bound _ _
    have len : (xs ++ b.drop xs.length).length = b.length := by
      rw [List.length_append,List.length_drop]
      omega
    refine ⟨_,len,input req rd len,?_⟩
    rw [len,← h.count,List.take_left]
    exact read_reply req rd h sp (sep rd)

theorem after_reply (caller : CoreTransfer.Caller origin) (req : Request origin d x s pre b)
    (sp : Window.Span Slot2.pages x.toNat (pre.length + b.length))
    (sep : d.writes = false → Virtual.Separate origin x (pre.length + b.length))
    (resp : Core.Return d s t v xs) :
    Block origin d x (pre.length + b.length) t ∧ CoreTransfer.Frame origin t ∧
      t.RIP = CoreTransfer.pc (sysOff d + 2) := by
  obtain ⟨b',len,call,reply⟩ := adjusted req sp sep resp
  refine ⟨?_,reply.frame req.frame,reply.resume.here.ip⟩
  obtain ⟨_,next⟩ := (((atTrap [.reply v] call).front caller).2 call.trap.pc_is_call).2 t reply
  have block := block_of_script next rfl
  have size : (pre ++ b'.take (copied s v)).length + (b'.drop (copied s v)).length =
      pre.length + b.length := by
    rw [List.length_append,List.length_take,List.length_drop,len]
    omega
  rw [size] at block
  exact block

end JobChannel.HTTPS.Agent.ProcessCore.Transfer
