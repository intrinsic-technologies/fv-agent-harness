import Harness.Proofs.WorkStatTrap
import Harness.Proofs.WorkStatFields
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.WorkStat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer (Word Resident)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared (CPU Loaded SpanAt Spills Changed sub_nat)
open ToolsElf ProcessResults Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness (Frame)
open _root_.JobChannel.Harness.Workspace (work)
open _root_.JobChannel.Harness.Tools (Action)
open Kernel.Spec.Guarantees.ProcessView (Call)
open Harness.Proofs.ProcessWorkspace (Paths)

variable {s t u : CPU} {f : Frame} {a : Action} {r : KernelRun}
  {k n i j : Nat} {e : ResultIO.Event}

theorem Trap.first (h : Trap s t) (ent : Entry s f a) :
    Resident t.external 0x10002c0d0 (ToolsArgs.outputs a).first := by
  have len := firstSize ent
  have lo := ent.low
  have p : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  exact h.frame.bytes ent.first (by omega) (by unfold Spills; intros; omega)

theorem Trap.args (h : Trap s t) (ent : Entry s f a) (paths : Paths r k n)
    (hit : ToolIO.Accepted r k j i f a) (here : ProcessTools.Sample r j 1 t)
    (issued : Call large r.state 1 j) (bound : j < k+n) :
    ToolIO.Arguments (r.state j) 1 (.stat (work a.first)) := by
  have r7 : (r.state j).cpu.GPR[7] = 0x10002c0d0 :=
    (here.equal.regs.gpr 7).symm.trans h.path
  have len := firstSize ent
  have p : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  refine ⟨by rw [here.rax,h.nr] <;> rfl,?_⟩
  change ToolIO.WorkPath (r.state j) 1 (r.state j).cpu.GPR[7].toNat _
  rw [r7]
  exact paths.first hit issued bound ((ProcessTools.buffer_iff
    (s := {t with GPR := (r.state j).cpu.GPR}) here.project here.maps
    (a := 0x10002c0d0) (bs := (ToolsArgs.outputs a).first) (.inl (by omega))).mp (h.first ent))

private theorem leave (site : Binary.Site wrapperCode u 0x225f) (mem : Loaded u.external)
    (sp : stackPtr u = stackPtr s - 8 - 8)
    (low : 0x103ef0408 ≤ (stackPtr s).toNat) (hi : (stackPtr s).toNat + 0xd0 ≤ 0x103ff0000)
    (top : stackTop u = gpr s 5)
    (ret : memLoad u.external (stackPtr u + 8) 64 = pcAt 0x1b61) :
    ∃ v, ProcessResults.Route u v ∧ ProcessTools.Path ProcessTools.OffGate u v ∧
      ReadyToStep v ∧ v.RIP = pcAt 0x1b61 ∧
      v.external = u.external ∧ stackPtr v = stackPtr s ∧
      gpr v 5 = gpr s 5 ∧ gpr v 0 = gpr u 0 := by
  have eight : (8 : Word).toNat = 8 := rfl
  have one : (stackPtr s - 8).toNat = (stackPtr s).toNat - 8 := sub_nat (by omega)
  have two : (stackPtr u).toNat = (stackPtr s - 8).toNat - 8 := by
    rw [sp,sub_nat (by omega),eight]
  obtain ⟨d,rd,ip,pop⟩ := ToolsTrace.popReg site (mem.read (.inr (by omega))) 0x2260 5 1
    (pop_r64_effect_step_data (pcAt 0x225f) 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data (pcAt 0x225f) 0x5d (by decide)) rfl rfl rfl
  have popped : stackPtr d = stackPtr u + 8 := pop.rsp
  have target : stackTop d = pcAt 0x1b61 := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pop.mem,popped,ret]
  have dsp : stackPtr d = stackPtr s - 8 := by rw [popped,sp,BitVec.sub_add_cancel]
  have ds : Binary.Site wrapperCode d 0x2260 :=
    ⟨rd,ip,site.wide,CodeIn.of_external_eq pop.mem site.text⟩
  have md : Loaded d.external := by rw [pop.mem]; exact mem
  obtain ⟨v,done⟩ := ToolsTrace.ret ds (md.read (.inr (by rw [dsp]; omega)))
    (by rw [target]; decide) rfl rfl
  have dest := done.rip.trans target
  have step := done.trace (by rw [dest]; kernel_rfl)
  have first : ProcessTools.OffGate u := by unfold ProcessTools.OffGate; rw [site.rip]; decide
  have last : ProcessTools.OffGate d := by unfold ProcessTools.OffGate; rw [ip]; decide
  exact ⟨v,.cons pop.trace (.one step),.cons first pop.trace (.cons last step (.nil _)),
    done.ready,dest,
    done.mem.trans pop.mem,by rw [done.rsp,dsp,BitVec.sub_add_cancel],
    (done.keep 5 (by decide)).trans (pop.set.trans top),
    (done.keep 0 (by decide)).trans (pop.keep 0 (by decide))⟩

theorem Trap.returned (h : Trap s t) (ent : Entry s f a)
    (hist : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (args : ToolIO.Arguments (r.state e.issue) 1 (.stat (work a.first)))
    (resume : Resume r k n e t u 0x225d) :
    ∃ v, ProcessResults.Route u v ∧ ProcessTools.Path ProcessTools.OffGate u v ∧
      Stat.Returned r k a e s v := by
  have change := resume.frame
  rw [h.dest] at change
  have low := ent.low
  have high := ent.space.2
  have b := buffer ent
  have area : ToolsShared.Area (stackPtr s + 0x40) 32 := .inr (by omega)
  have r6 := (resume.before.equal.regs.gpr 6).symm.trans h.dst
  obtain ⟨fc,record⟩ := file hist resume.lo resume.hi resume.call resume.next args
    resume.after resume.maps (stackPtr s) (congrArg BitVec.toNat r6) area
  have mu := change.live h.request.image
  have sp : stackPtr u = stackPtr t := resume.kept 4 (by decide) (by decide)
    (by decide) (by decide)
  have eight : (8 : Word).toNat = 8 := rfl
  have one : (stackPtr s - 8).toNat = (stackPtr s).toNat - 8 := sub_nat (by omega)
  have two : (stackPtr t).toNat = (stackPtr s - 8).toNat - 8 := by
    rw [h.sp,sub_nat (by omega),eight]
  have three : (stackPtr t + 8).toNat = (stackPtr s).toNat - 8 := by
    rw [h.sp,BitVec.sub_add_cancel,one]
  have top : stackTop u = gpr s 5 := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [sp,change.load _ _ (by omega) (by unfold SpanAt; intros; omega),h.saved]
  have ret : memLoad u.external (stackPtr u + 8) 64 = pcAt 0x1b61 := by
    rw [sp,change.load _ _ (by omega) (by unfold SpanAt; intros; omega),h.ret]
  obtain ⟨v,route,guard,ready,ip,mem,stack,bp,rax⟩ := leave
    ⟨resume.ready,resume.ip,by decide,mu.code wrapperFound⟩ mu (sp.trans h.sp) low high top ret
  have frame : Changed s.external v.external (fun j =>
      Spills s 2 j ∨ SpanAt (stackPtr s + 0x40) 32 j) := by
    rw [mem]
    exact (h.frame.widen (fun _ h => .inl h)).trans (change.widen (fun _ h => .inr h))
  have buf : PartialReply v [] := ent.buf.move frame (by unfold Spills SpanAt; intros; omega)
  have len := firstSize ent
  have p : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have slots := SavedSlots.ofChange ent.space stack frame
    (by unfold Spills SpanAt; intros; omega)
  refine ⟨v,route,guard,slots,⟨ready,ip,by decide,buf.image.code ToolsEffects.body1b4cFound⟩,
    bp,buf,frame.bytes ent.first (by omega) (by unfold Spills SpanAt; intros; omega),
    by rw [rax,resume.result],fc,?_⟩
  intro good
  obtain ⟨inode,path,fields⟩ := record good
  refine ⟨inode,path,?_⟩
  exact ⟨by rw [stack,mem]; exact fields.mode,
    by rw [stack,mem]; exact fields.uid,by rw [stack,mem]; exact fields.size⟩

theorem guardedStat (r : KernelRun) (k n : Nat) : GuardedStat r k n :=
  ⟨trap,Trap.args,Trap.returned⟩

end JobChannel.HTTPS.Agent.WorkStat
