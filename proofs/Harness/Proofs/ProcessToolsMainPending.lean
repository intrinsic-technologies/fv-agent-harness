import Harness.Proofs.ProcessToolsMainFlow

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Controller (ReplyHead word natWord)
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Away Commit Attribution PipeHistory)
open ToolsShared Harness.Spec.Runtime Harness.Spec.Headline
open _root_.JobChannel.Harness
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {s : CPU} {fs : List Frame}
    {who : Attribution} {raw : Bytes}

private abbrev commandPipe := Pipes.index _root_.JobChannel.Harness.Pipe.command

private theorem singleCopy (owns : CommandIssues r k n who)
    (hist : PipeHistory who large r.state k (k+n))
    (start : User r.state j 1) (away : Away r.state 1 j l) (lo : k ≤ j)
    (le : j ≤ l) (hi : l ≤ k+n) (zero : ProcessView.nr r.state j = 0) :
    ∃ xs : Bytes, Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ++ xs ∧
      xs.length ≤ (r.state j).cpu.GPR[2].toNat := by
  have upto (m : Nat) (lower : j-k ≤ m) (upper : k+m ≤ l) :
      ∃ xs : Bytes, Pipes.taken r k m .command = Pipes.taken r k (j-k) .command ++ xs ∧
        (xs = [] ∨ ∃ t < k+m, Commit r.state k t commandPipe false xs ∧ who t = (1,j) ∧
          xs.length ≤ (r.state j).cpu.GPR[2].toNat) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lower
    clear lower
    induction d with
    | zero => exact ⟨[],by rw [Nat.add_zero,List.append_nil],.inl rfl⟩
    | succ d ih =>
      obtain ⟨xs,eq,h⟩ := ih (by omega)
      rw [Nat.add_succ,Pipes.taken_next,eq]
      by_cases empty : Pipes.read r k (j-k+d) .command = []
      · rw [empty,List.append_nil]
        refine ⟨xs,rfl,h.imp_right ?_⟩
        rintro ⟨t,bound,cm,id,limit⟩
        exact ⟨t,by omega,cm,id,limit⟩
      let ys := Pipes.read r k (j-k+d) .command
      have cm : Commit r.state k (k+(j-k+d)) commandPipe false ys := by
        refine ⟨by omega,?_⟩
        rw [Nat.add_sub_cancel_left]
        exact Pipes.read_transfer.mpr ⟨empty,rfl⟩
      obtain ⟨id,src⟩ := issued_here owns start away hi (by omega) (by omega) cm
      have nil : xs = [] := by
        rcases h with nil | ⟨t,bound,old,owner,_⟩
        · exact nil
        have same := hist.once t (by omega) _ (by omega) commandPipe false xs ys 1 j
          old cm owner id zero
        exact (Nat.ne_of_lt bound same).elim
      have limit : ys.length ≤ (r.state j).cpu.GPR[2].toNat := by
        rcases src.operation with ⟨_,copied⟩ | vector
        · have size : ys.length = min (min (r.state j).cpu.GPR[2].toNat
              ProcessView.Rings.capacity) (ProcessView.Rings.count r.state (k+(j-k+d)) commandPipe) :=
            copied.1
          rw [size]
          exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
        · change ProcessView.nr r.state j = 2 at vector
          omega
      rw [nil,List.append_nil]
      exact ⟨ys,rfl,.inr ⟨k+(j-k+d),by omega,cm,id,limit⟩⟩
  obtain ⟨xs,eq,nil | ⟨_,_,_,_,limit⟩⟩ := upto (l-k) (by omega) (by omega)
  · exact ⟨xs,eq,by rw [nil]; exact Nat.zero_le _⟩
  exact ⟨xs,eq,limit⟩

private theorem oneFrame (ok : ∀ f ∈ fs, f.ok .command)
    (endOfFrame : ∀ f tail, _root_.JobChannel.Harness.parse .command raw = .got f tail → tail = []) (fuel : Nat) :
    (drain .command fuel (stream fs ++ raw)).length ≤ fs.length + 1 := by
  induction fs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => exact Nat.zero_le _
    | succ fuel =>
      change (drain .command (fuel+1) raw).length ≤ 1
      rw [drain]
      cases hit : _root_.JobChannel.Harness.parse .command raw with
      | invalid | partialFrame => exact Nat.zero_le _
      | got f tail =>
        rw [endOfFrame f tail hit]
        cases fuel <;> exact Nat.le_refl _
  | cons f fs ih =>
    cases fuel with
    | zero => exact Nat.zero_le _
    | succ fuel =>
      obtain ⟨head,rest⟩ := List.forall_mem_cons.mp ok
      change (drain .command (fuel+1) ((f.bytes ++ stream fs) ++ raw)).length ≤ _
      rw [List.append_assoc,drain,parse_encoded head,List.length_cons,List.length_cons]
      exact Nat.succ_le_succ (ih rest fuel)

private theorem remainingBound {left : Nat} {x : Word} (active : Active r j 1 s)
    (req : ToolsElf.Issued s 0 x left) :
    (r.state j).cpu.GPR[2].toNat ≤ left := by
  have count : (r.state j).cpu.GPR[2] = word (min left 4096) :=
    (active.equal.regs.gpr 2).symm.trans req.length
  rw [count,natWord (by omega)]
  exact Nat.min_le_left _ _

private theorem Reading.bound (part : Reading raw s) (active : Active r j 1 s)
    {xs : Bytes} (bound : xs.length ≤ (r.state j).cpu.GPR[2].toNat) :
    ∀ f tail, _root_.JobChannel.Harness.parse .command (raw ++ xs) = .got f tail → tail = [] := by
  intro f tail hit
  obtain ⟨ok,bytes⟩ := parse_exact hit
  apply List.eq_nil_of_length_eq_zero
  cases part with
  | prefixBytes trap _ _ =>
    have le := Nat.le_trans bound (remainingBound active trap.call)
    have small := trap.size
    have eq := congrArg List.length bytes
    simp only [Frame.bytes,Frame.header,le32,List.length_append,List.length_cons,
      List.length_nil] at eq
    omega
  | @bodyBytes pre head _ trap _ _ =>
    have le := Nat.le_trans bound (remainingBound active trap.call)
    have small : f.body.length < 2^32 := fits_in_header (dir := .command) (t := f.tag) ok
    have more := trap.more
    simp only [ReplyHead.bytes,Frame.bytes,Frame.header,le32,
      List.cons_append,List.nil_append,List.cons.injEq] at bytes
    obtain ⟨_,a,b,c,d,rest⟩ := bytes
    have size : head.size = f.body.length := by
      rw [← le32_exact head.small,← le32_exact small,a,b,c,d]
    have eq := congrArg List.length rest
    rw [List.length_append,List.length_append] at eq
    omega

theorem Receiving.bound (read : Receiving r k j fs s)
    (owns : CommandIssues r k n who) (hist : PipeHistory who large r.state k (k+n))
    (active : Active r j 1 s) (away : Away r.state 1 j l) (lo : k ≤ j)
    (le : j ≤ l) (hi : l ≤ k+n) (ok : ∀ f ∈ fs, f.ok .command) :
    (ToolIO.frames r k (l-k)).length ≤ fs.length+1 := by
  obtain ⟨raw,seen,part⟩ := read
  have zero : ProcessView.nr r.state j = 0 := congrArg BitVec.toNat (active.rax.trans part.offer.2.1)
  obtain ⟨xs,eq,limit⟩ := singleCopy owns hist active.user away lo le hi zero
  unfold ToolIO.frames
  rw [eq,seen,List.append_assoc]
  exact oneFrame ok (part.bound active limit) _

theorem InputFlow.bound (flow : InputFlow r k j fs s)
    (owns : CommandIssues r k n who) (hist : PipeHistory who large r.state k (k+n))
    (motion : Follows r k n 1) (away : Away r.state 1 j l)
    (lo : k ≤ j) (step : j < k+n) (le : j ≤ l) (hi : l ≤ k+n)
    (ok : ∀ f ∈ fs, f.ok .command)
    (before : (ToolIO.frames r k (j-k)).length ≤ fs.length+1)
    (pending : ¬ ∃ f, Complete r k j fs s f) :
    (ToolIO.frames r k (l-k)).length ≤ fs.length+1 := by
  have keep (same : Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command) :
      (ToolIO.frames r k (l-k)).length ≤ fs.length+1 := by
    unfold ToolIO.frames at before ⊢
    rw [same]
    exact before
  obtain ⟨t,path,goal⟩ := flow.plan
  cases path with
  | cons _ first _ =>
    have miss := (motion j lo step _ _ flow.active first).1
    exact keep (taken_same owns flow.active.user away le hi (fun call _ _ => miss call))
  | nil =>
    rcases goal with stop | read | done
    · have exit : ProcessView.nr r.state j = 25 := by
        rw [ProcessView.nr,flow.active.rax,stop.nr]
        rfl
      exact keep (taken_same owns flow.active.user away le hi (fun _ _ bad => by omega))
    · exact read.bound owns hist flow.active away lo le hi ok
    · exact (pending done).elim

end JobChannel.HTTPS.Agent.ProcessTools.Main
