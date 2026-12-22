import Harness.Proofs.ProcessWorkRunWrapper
import Harness.Proofs.ProcessWorkRunFork
import Harness.Proofs.ProcessResultsRunSpec
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.Harness Harness.Spec.Headline
open ToolsShared ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u v w : CPU} {a : Tools.Action} {f : Frame} {r : KernelRun}
  {k n : Nat} {e : ResultIO.Event}

def pair (s : CPU) := stackPtr s + 0x90

theorem pair_addr (space : StackRoom s) :
    (pair s).toNat = (stackPtr s).toNat + 0x90 := by
  unfold StackRoom at space
  exact bump_nat _ 0x90 (by omega)

theorem pair_bp (bp : gpr s 5 = stackPtr s + 0xc0) : gpr s 5 + (-48#64) = pair s := by
  rw [bp,BitVec.add_assoc]
  rfl

structure AtPipe (s t : CPU) : Prop where
  req : Request t 0x225d
  number : gpr t 0 = 27
  dest : gpr t 7 = pair s
  flags : gpr t 6 = 0
  wrapper : ∃ u v, Wrapper.Frame u v t 0x1c48 ∧ u.external = s.external ∧
    stackPtr u = stackPtr s ∧ gpr u 5 = gpr s 5 ∧ gpr u 15 = 0

theorem pipe (entry : Entry s f a) (tool : a.tool = .run) :
    ∃ t, Guard s t ∧ AtPipe s t := by
  have image := entry.buf.image
  have start : Binary.Site body1c35 s 0x1c35 :=
    ⟨entry.ready,by rw [entry.ip,tool]; rfl,ToolsShared.wide,image.code body1c35Found⟩
  obtain ⟨u,path,zero,num,dest,flags,sp,bp⟩ := Fork.pipeSetup start
  have stack : stackPtr u = stackPtr s := sp
  have low := entry.low
  have space := entry.space
  have upper := space.2
  have live : Loaded u.external := path.mem.symm ▸ image
  have addr : (pushAddr u).toNat = (stackPtr s).toNat - 8 := by
    rw [pushAddr,stack]
    exact sub_nat (by change 8 ≤ _; omega)
  obtain ⟨v,push⟩ := Fork.call1c43 path.toSite (live.write (.inr (by omega)))
  obtain ⟨t,go,h⟩ := Wrapper.enter (by unfold ProcessTools.OffGate; rw [path.rip]; decide) push live (by rw [stack]; exact low)
    (by rw [stack]; omega) (by decide)
  have nr := h.number.trans num
  have ptr := h.arg0.trans (dest.trans (pair_bp entry.bp))
  have opts := h.arg1.trans flags
  refine ⟨t,(guarded path.route).join go,?_,nr,ptr,opts,
    ⟨u,v,h,path.mem,stack,bp,zero⟩⟩
  refine ⟨h.entered.ready,h.writes.live live,h.entered.rip,by decide,by rw [nr]; decide,
    by intro h; rw [nr] at h; exact absurd h (by decide),?_⟩
  intro i write
  rw [destinations,nr,ptr] at write
  change SpanAt (pair s) 8 i at write
  have := pair_addr space
  unfold SpanAt at write
  exact .inr (by omega)

theorem AtPipe.leave (entry : Entry s f a) (h : AtPipe s t)
    (reply : Resume r k n e t w 0x225d) :
    ∃ z, Guard w z ∧ ProcessResults.Run.Parent a s z 0x1c48 ∧ z.external = w.external ∧
      (gpr z 0).toInt = e.code r ∧ gpr z 15 = 0 := by
  obtain ⟨u,v,frame,mem,stack,bp,zero⟩ := h.wrapper
  have changed : Changed t.external w.external (SpanAt (pair s) 8) := by
    have delta := reply.frame
    unfold destinations at delta
    rw [h.number,h.dest] at delta
    exact delta
  have addr := pair_addr entry.space
  obtain ⟨z,go,ok,ip,same,sp,pointer,value,preserved⟩ := frame.leave (by decide)
    reply.ready reply.ip (reply.kept 4 (by decide) (by decide) (by decide) (by decide)) changed
    (by rw [stack]; unfold SpanAt; intros; omega)
  have finalsp := sp.trans stack
  have reg := preserved (reply.kept 15 (by decide) (by decide) (by decide) (by decide))
  have low := entry.low
  have delta : Changed s.external z.external (fun i => 0x103ef0000 ≤ i ∧
      i < (stackPtr s).toNat + 0x98) := by
    rw [same,← mem]
    exact (frame.writes.widen (by unfold Spills; rw [stack]; intros; omega)).trans
      (changed.widen (by unfold SpanAt; intros; omega))
  have valid := (Tools.prepare_safe entry.prepared).first.2.1
  have size : (ToolsArgs.outputs a).first.length ≤ 256 := by
    change (a.first.bytes ++ [0]).length ≤ 256
    rw [List.length_append,List.length_singleton]
    omega
  have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  refine ⟨z,go,⟨SavedSlots.ofChange entry.space finalsp delta (by intros; omega),ok,ip,
    entry.buf.move delta (by intros; omega),?_,
    delta.bytes entry.first (by omega) (by intros; omega)⟩,same,?_,reg.trans zero⟩
  · rw [pointer,bp,entry.bp,finalsp]
  · rw [value,reply.result]

end Harness.Proofs.ProcessWorkRun
