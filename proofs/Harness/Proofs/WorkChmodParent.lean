import Harness.Proofs.WorkChmodReceipt
import Harness.Proofs.WorkChmodChecked
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.WorkChmod
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs ProcessResults Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {s t u : CPU} {xs : Bytes}
open Harness.Spec.Runtime (large)
open Harness.Proofs.ProcessWorkspace (Paths)
open ProcessTools (Sample)

variable {r : KernelRun} {k n i j pc md : Nat} {f : Frame} {a : Tools.Action}
  {e : ResultIO.Event}

theorem beginCall (traced : Checked) (entry : ProcessResults.Entry s f a)
    (tool : a.tool = .chmod) :
    ∃ t, ProcessResults.Route s t ∧
      match Workspace.mode a.value with
      | none => Exit s t (if ResultIO.modeLengthError a.value then 0x1eaf else 0x2009)
      | some m => WorkChmod.Trap s t m := by
  have ip := entry.ip
  rw [tool] at ip
  have high := entry.space.2
  exact traced entry.prepared tool entry.ready ip entry.buf.image entry.low (by omega) entry.value

private theorem firstBound (prepared : Tools.prepare f = some a) :
    (ToolsArgs.outputs a).first.length ≤ 256 := by
  have decoded := (toolArgs_model_matches_prepare f).trans prepared
  obtain ⟨first,_,_⟩ := toolArgs_model_work_confined decoded
  obtain ⟨path,eq,bound,_⟩ := first.layout
  rw [eq,List.length_append]
  simp only [List.length_cons,List.length_nil]
  omega

private theorem firstPreserved (entry : ProcessResults.Entry s f a)
    (diff : Changed s.external t.external (Spills s 2)) :
    Resident t.external 0x10002c0d0 (ToolsArgs.outputs a).first := by
  have low := entry.low
  have bound := firstBound entry.prepared
  have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  exact diff.bytes entry.first (by omega) (by unfold Spills; intros; omega)

private theorem valuePreserved (entry : ProcessResults.Entry s f a)
    (diff : Changed s.external t.external (Spills s 2)) :
    Resident t.external 0x100030210 (ToolsArgs.outputs a).value := by
  have low := entry.low
  have decoded := (toolArgs_model_matches_prepare f).trans entry.prepared
  have bound : (ToolsArgs.outputs a).value.length ≤ 65537 := (toolArgs_value_safe decoded).2.2.2
  have base : (0x100030210 : Word).toNat = 0x100030210 := rfl
  exact diff.bytes entry.value (by omega) (by unfold Spills; intros; omega)

theorem Exit.reply (out : Exit s t pc) (entry : ProcessResults.Entry s f a) :
    Edit.AtReply s t pc := by
  have low := entry.low
  exact ⟨SavedSlots.ofChange entry.space out.sp out.frame (by unfold Spills; intros; omega),
    out.ready,out.ip,
    entry.buf.move out.frame (by unfold Spills; intros; omega)⟩

private theorem Trap.empty (hit : WorkChmod.Trap s t md) (i : Nat) : ¬ destinations t i := by
  unfold destinations
  rw [hit.nr]
  exact fun h => h

theorem Trap.request (hit : WorkChmod.Trap s t md) (entry : ProcessResults.Entry s f a) :
    ProcessResults.Request t 0x225d := by
  refine ⟨hit.ready,hit.frame.live entry.buf.image,hit.ip,by decide,?_,?_,?_⟩
  · rw [hit.nr]; decide
  · rw [hit.nr]; intro h; exact False.elim ((by decide : ¬ ((10 : Word) = 0 ∨ 10 = (1 : Word))) h)
  · exact fun d h => (hit.empty d h).elim

theorem Trap.number (hit : WorkChmod.Trap s t md) (sample : Sample r j 1 t) :
    ToolIO.FileNumber (r.state j) 1 := by
  unfold ToolIO.FileNumber
  rw [sample.rax,hit.nr]
  exact .inl (by decide)

theorem Trap.arguments (hit : WorkChmod.Trap s t md) (entry : ProcessResults.Entry s f a)
    (paths : Paths r k n) (sample : Sample r j 1 t) (accepted : ToolIO.Accepted r k j i f a)
    (call : Kernel.Spec.Guarantees.ProcessView.Call large r.state 1 j) (hi : j < k+n) :
    ToolIO.Arguments (r.state j) 1 (.chmod (Workspace.work a.first) md) := by
  have bound := firstBound entry.prepared
  have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have path := paths.first accepted call hi ((ProcessTools.buffer_iff
    (s := {t with GPR := (r.state j).cpu.GPR}) sample.project sample.maps
    (a := 0x10002c0d0) (bs := (ToolsArgs.outputs a).first) (.inl (by omega))).mp
      (firstPreserved entry hit.frame))
  have arg : (r.state j).cpu.GPR[7] = gpr t 7 := (sample.equal.regs.gpr 7).symm
  have mode : (r.state j).cpu.GPR[6] = gpr t 6 := (sample.equal.regs.gpr 6).symm
  refine ⟨?_,?_,?_⟩
  · rw [sample.rax,hit.nr]; rfl
  · rw [arg,hit.path]; exact path
  · rw [mode]; exact hit.mode

private theorem Trap.finishAlong {path : CPU → CPU → Prop} (hit : WorkChmod.Trap s t md)
    (resume : ∀ u : CPU, ReadyToStep u → u.RIP = pcAt 0x225f →
      Changed t.external u.external (fun _ => False) → stackPtr u = stackPtr t →
      ∃ v, path u v ∧ Exit s v 0x1f97 ∧ gpr v 0 = gpr u 0)
    (entry : ProcessResults.Entry s f a)
    (history : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (args : ToolIO.Arguments (r.state e.issue) 1 (.chmod (Workspace.work a.first) md))
    (back : ProcessResults.Resume r k n e t u 0x225d) :
    ∃ v, path u v ∧
      Edit.Returned r k e (.chmod (Workspace.work a.first) md) s v 0x1f97 a ∧
      Resident v.external 0x100030210 (ToolsArgs.outputs a).value := by
  have frame := back.frame.widen (Q := fun _ => False) hit.empty
  have sp : stackPtr u = stackPtr t := back.kept 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,route,out,result⟩ := resume u back.ready back.ip frame sp
  exact ⟨v,route,⟨out.reply entry,fileCall history back.lo back.hi back.call back.next args,
    by rw [result]; exact back.result,firstPreserved entry out.frame⟩,
    valuePreserved entry out.frame⟩

theorem Trap.finish (hit : WorkChmod.Trap s t md) (entry : ProcessResults.Entry s f a)
    (history : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (args : ToolIO.Arguments (r.state e.issue) 1 (.chmod (Workspace.work a.first) md))
    (back : ProcessResults.Resume r k n e t u 0x225d) :
    ∃ v, ProcessResults.Route u v ∧
      Edit.Returned r k e (.chmod (Workspace.work a.first) md) s v 0x1f97 a ∧
      Resident v.external 0x100030210 (ToolsArgs.outputs a).value :=
  hit.finishAlong hit.resume entry history args back

theorem guarded : GuardedChmod r k n := by
  constructor
  · intro s f a entry tool
    have ip := entry.ip
    rw [tool] at ip
    have high := entry.space.2
    obtain ⟨t,path,last⟩ := guardedTrace entry.prepared tool entry.ready ip entry.buf.image
      entry.low (by omega) entry.value
    refine ⟨t,Safe.route path,path,?_⟩
    cases mode : Workspace.mode a.value with
    | none =>
      rw [mode] at last
      change Exit s t (if ResultIO.modeLengthError a.value then 0x1eaf else 0x2009) at last
      exact ⟨above (by rw [last.ip]; split <;> decide),last.reply entry⟩
    | some m =>
      rw [mode] at last
      change GuardedTrap s t m at last
      exact ⟨above (by rw [last.ip]; decide),last,last.toTrap.request entry⟩
  · intro s t f a i j m hit entry paths accepted sample call hi
    exact hit.toTrap.arguments entry paths sample accepted call hi
  · intro s t u f a e m hit entry history args back
    obtain ⟨v,path,reply,data⟩ :=
      hit.toTrap.finishAlong (path := Safe) hit.guarded entry history args back
    exact ⟨v,Safe.route path,path,reply,data⟩

theorem chmodPrefix (paths : Paths r k n)
    (history : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n)) :
    Edit.ChmodPrefix r k n := by
  intro i f a live j s session tool start entry
  obtain ⟨t,route,endAt⟩ := beginCall checked entry tool
  obtain ⟨l,le,active⟩ := session.route start route
  cases mode : Workspace.mode a.value with
  | none =>
    rw [mode] at endAt
    exact ⟨l,t,le,active,Exit.reply endAt entry⟩
  | some md =>
    rw [mode] at endAt
    change WorkChmod.Trap s t md at endAt
    obtain ⟨e,u,before,atIssue,back,atResume⟩ := session.resume active (endAt.request entry)
    have order := back.next.order
    have bound := back.hi
    have args := endAt.arguments entry paths back.before (session.accepted atIssue) back.call (by omega)
    obtain ⟨v,path,reply,modeData⟩ := endAt.finish entry history args back
    obtain ⟨last,after,done⟩ := session.route atResume path
    exact ⟨e,last,v,by omega,done,reply,modeData⟩

end JobChannel.HTTPS.Agent.WorkChmod
