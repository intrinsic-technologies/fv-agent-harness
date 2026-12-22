import Harness.Proofs.ProcessWorkRunDiagTextOps
import Harness.Proofs.ProcessResultsMessages
import Harness.Proofs.ProcessResultsScan
import Harness.Proofs.ProcessResultsStringCopy
import Harness.Proofs.ProcessResultsRoute

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace Harness.Proofs.ProcessWorkRun.Diagnostic
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open JobChannel.HTTPS.Agent ToolsShared ToolsEffects
open ToolsElf (strCode strFound)
open JobChannel.Controller (word natWord)
open JobChannel.Harness (literal)
open ProcessResults (StringInput scanString Message Route)

variable {s t a : CPU} {sp : Word} {n pc ret : Nat}

theorem Stack.pushLoc (h : Stack sp) (rsp : stackPtr s = sp) :
    (pushAddr s).toNat + 8 = sp.toNat := by
  have lo := h.low
  rw [pushAddr,rsp,sub_nat (by change 8 ≤ _; omega)]
  change sp.toNat - 8 + 8 = _
  omega

theorem Buffer.pushRoom (buf : Buffer sp s n) (rsp : stackPtr s = sp) :
    DataWritable s (pushAddr s) 8 := by
  have := buf.stack.pushLoc rsp
  have lo := buf.stack.low
  have hi := buf.stack.high
  exact buf.image.write (.inr (by omega))

theorem Buffer.pushed (buf : Buffer sp s n) (rsp : stackPtr s = sp)
    (call : ToolsTrace.Pushed s a pc (pcAt ret)) : Buffer sp a n := by
  have := buf.stack.pushLoc rsp
  have lo := buf.stack.low
  have hi := buf.stack.high
  have delta : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [call.mem]
    exact change _ _ _ (by omega)
  exact buf.keep delta (by unfold SpanAt; intros; omega)

private theorem copyText (site : Binary.Site strCode s 0x11e0)
    (buf : Buffer sp s 0) (rsp : (stackPtr s).toNat + 8 = sp.toNat)
    (ptr : gpr s 7 = descriptor sp) (src : gpr s 6 = 0x1000032b3)
    (old : gpr s 0 = 0) (len : gpr s 1 = 15) (amount : gpr s 8 = 15)
    (fits : (gpr s 2).toNat = 63) :
    ∃ t, ToolsTrace.LocalPath strCode s t ∧ Binary.Site strCode t 0x1202 ∧
      Buffer sp t 0 ∧ Keep s t [0,1,2,8,9,10] ∧ gpr t 8 = 15 ∧ stackTop t = stackTop s := by
  have lo := buf.stack.low
  have hi := buf.stack.high
  have start := buf.stack.locations.2.2.2.2
  have stk : (pushAddr s).toNat + 8 = (stackPtr s).toNat := by
    rw [pushAddr,sub_nat (by change 8 ≤ _; omega)]
    change (stackPtr s).toNat - 8 + 8 = _
    omega
  obtain ⟨a,push⟩ := ToolsTrace.pushReg site (buf.image.write (.inr (by omega)))
    0x11e1 5 1 (push_r64_effect_step_data 0x1000011e0 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000011e0 0x55 (by decide)) rfl rfl rfl
  have spill : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [push.mem]
    exact change _ _ _ (by omega)
  have ba := buf.keep spill (by unfold SpanAt; intros; omega)
  obtain ⟨b,pb,dest,idx,num,keep⟩ := readyText (off := 0) ba.stack
    ⟨push.ready,push.rip,wide,ba.image.code strFound⟩ ba.image
    ((push.keep 7 (by decide)).trans ptr) ((push.keep 0 (by decide)).trans old) ba.pointer
    (by rw [push.keep 1 (by decide),push.keep 2 (by decide),len,fits]; decide)
  have bb : Buffer sp b 0 := ba.same pb.mem
  have printed : (literal "execve failed: ").length = 15 := by decide
  have data := Message.execFailed.source bb.image
  have srcEnd : (0x1000032b3 : Word).toNat = 0x1000032b3 := rfl
  have input : StringInput b 0x1000032b3 (storage sp) (literal "execve failed: ") :=
    ⟨bb.image,data.src.data.head,.inl (by rw [printed]; omega),.inr (by rw [printed]; omega),
      by omega,.inr (by rw [printed]; omega),
      (keep 6 (by decide)).trans ((push.keep 6 (by decide)).trans src),
      by rw [dest,bump_zero],by rw [num,push.keep 1 (by decide),len,printed]; rfl⟩
  obtain ⟨u,copy⟩ := input.copy pb.toSite idx (by rw [printed]; decide)
  have bc := bb.keep copy.change (by unfold SpanAt; intros; omega)
  have spU : stackPtr u = pushAddr s :=
    (copy.keep 4 (by decide) (by decide)).trans ((keep 4 (by decide)).trans push.sp)
  obtain ⟨t,ready,ip,pop⟩ := ToolsTrace.popReg copy.finish
    (bc.image.read (.inr (by rw [spU]; omega))) 0x1202 5 1
    (pop_r64_effect_step_data 0x100001201 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001201 0x5d (by decide)) rfl rfl rfl
  have bp : stackTop u = gpr s 5 := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [spU,copy.change.load _ _ (by omega) (by unfold SpanAt; intros; omega),pb.mem,push.slot]
  have bt : Buffer sp t 0 := bc.same pop.mem
  have st : stackPtr t = stackPtr s := by rw [pop.rsp,spU,pushAddr]; exact BitVec.sub_add_cancel _ _
  have first : Member strCode s := by rw [Member,site.rip]; decide
  have last : Member strCode u := by rw [Member,copy.finish.rip]; decide
  refine ⟨t,.cons first push.trace (pb.route.join (copy.path.join (.cons last pop.trace (.nil _)))),
    ⟨ready,ip,wide,bt.image.code strFound⟩,bt,?_,?_,?_⟩
  · intro i ne
    by_cases r4 : i = 4
    · subst i; exact st
    by_cases r5 : i = 5
    · subst i; exact pop.set.trans bp
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [pop.keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨r4,r5⟩),
      copy.keep i ne.2.1 ne.2.2.2.2.1,
      keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨ne.1,ne.2.1,ne.2.2.1,r5⟩),
      push.keep i (by simp only [List.mem_singleton]; exact r4)]
  · rw [pop.keep 8 (by decide),copy.keep 8 (by decide) (by decide),keep 8 (by decide),
      push.keep 8 (by decide),amount]
  · change memLoad t.external (stackPtr t) 64 = memLoad s.external (stackPtr s) 64
    rw [st,pop.mem,copy.change.load _ _ (by omega) (by unfold SpanAt; intros; omega),pb.mem,
      spill.load _ _ (by omega) (by unfold SpanAt; intros; omega)]

theorem text (site : Binary.Site body209a s 0x2182) (buf : Buffer sp s 0)
    (rsp : stackPtr s = sp) (ptr : gpr s 7 = descriptor sp) (src : gpr s 6 = 0x1000032b3) :
    ∃ t, Route s t ∧ Binary.Site body209a t 0x2187 ∧ Buffer sp t 15 ∧
      stackPtr t = sp ∧ gpr t 5 = gpr s 5 ∧ gpr t 3 = gpr s 3 ∧ gpr t 14 = gpr s 14 := by
  have lo := buf.stack.low
  have hi := buf.stack.high
  have addr := buf.stack.pushLoc rsp
  have count := buf.stack.locations.2.1
  obtain ⟨a,call⟩ := call2182 site (buf.pushRoom rsp)
  have ba := buf.pushed rsp call
  have source : ToolsArgs.CStringAt a (gpr a 6) (literal "execve failed: ") := by
    rw [call.keep 6 (by decide),src]
    exact Message.execFailed.source ba.image
  obtain ⟨b,pb,kb,len⟩ := scanString ⟨call.ready,call.rip,wide,ba.image.code strFound⟩ source
  have bb : Buffer sp b 0 := ba.same pb.mem
  have bl : gpr b 1 = 15 := by rw [len]; decide
  obtain ⟨c,pc,old,amt,space,kc⟩ := fitText bb.stack pb.toSite bb.image
    ((kb 7 (by decide)).trans ((call.keep 7 (by decide)).trans ptr)) bb.count bb.capacity
    (by decide) (by rw [bl]; decide)
  rw [ite_eq_right (by rw [bl]; decide : gpr b 1 ≠ 0)] at pc
  have bc : Buffer sp c 0 := bb.same pc.mem
  have stable (i : Reg) (ne : i ∉ [0,2,8,9,10]) (one : i ≠ 1) (four : i ≠ 4) :
      gpr c i = gpr s i :=
    (kc i ne).trans ((kb i (by simpa only [List.mem_singleton] using one)).trans
      (call.keep i (by simpa only [List.mem_singleton] using four)))
  have sc : stackPtr c = pushAddr s := (kc 4 (by decide)).trans ((kb 4 (by decide)).trans call.sp)
  obtain ⟨d,path,sd,bd,kd,size,saved⟩ := copyText pc.toSite bc (by rw [sc]; exact addr)
    ((stable 7 (by decide) (by decide) (by decide)).trans ptr)
    ((stable 6 (by decide) (by decide) (by decide)).trans src) old
    ((kc 1 (by decide)).trans bl) (amt.trans bl) space
  have kept (i : Reg) (ne : i ∉ [0,1,2,8,9,10]) (four : i ≠ 4) : gpr d i = gpr s i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    refine (kd i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ne)).trans
      (stable i ?_ ne.2.1 four)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨ne.1,ne.2.2⟩
  obtain ⟨e,pe⟩ := incrementText bd.stack sd bd.image ((kept 7 (by decide) (by decide)).trans ptr)
  have tail := pe.path sd.tracked
  have value : memLoad d.external (descriptor sp + 8) 64 + gpr d 8 = word 15 := by
    rw [bd.count,size]; rfl
  rw [value] at pe
  obtain ⟨be,delta⟩ := bd.update (by decide : 15 ≤ 63) pe.mem
  have se : Binary.Site strCode e 0x1206 := ⟨pe.ready,pe.rip,wide,be.image.code strFound⟩
  have spE : stackPtr e = pushAddr s := (congrFun pe.regs 4).trans ((kd 4 (by decide)).trans sc)
  have top : stackTop e = pcAt 0x2187 := by
    change memLoad e.external (stackPtr e) 64 = _
    rw [spE,delta.load _ _ (by omega) (by unfold SpanAt; intros; omega)]
    have spD : stackPtr d = pushAddr s := (kd 4 (by decide)).trans sc
    change memLoad d.external (stackPtr d) 64 = memLoad c.external (stackPtr c) 64 at saved
    rw [spD,sc] at saved
    rw [saved,pc.mem,pb.mem,call.slot]
  obtain ⟨t,out⟩ := ToolsTrace.ret se (be.image.read (.inr (by rw [spE]; omega)))
    (by rw [top]; exact Nat.lt_of_lt_of_le (by decide) wide) rfl rfl
  have rip := out.rip.trans top
  have bt : Buffer sp t 15 := be.same out.mem
  have reg (i : Reg) (ne : i ∉ [0,1,2,8,9,10]) (four : i ≠ 4) : gpr t i = gpr s i := by
    rw [out.keep i (by simpa only [List.mem_singleton] using four),pe.regs,kept i ne four]
  exact ⟨t,(((((Route.one call.trace).append pb.route).append pc.route).append path).append tail).join
    (.one (out.trace (by rw [rip]; exact call.resume))),
    ⟨out.ready,rip,wide,bt.image.code body209aFound⟩,bt,
    by rw [out.rsp,spE,pushAddr,BitVec.sub_add_cancel,rsp],
    reg 5 (by decide) (by decide),reg 3 (by decide) (by decide),reg 14 (by decide) (by decide)⟩

end Harness.Proofs.ProcessWorkRun.Diagnostic
