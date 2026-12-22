import Harness.Proofs.ProcessResultsReset
import Harness.Proofs.ToolsSharedLib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
variable {s t u origin : CPU}
open ToolsElf (resetCode resetFound)

variable {a : CPU} {ret : Nat}

def resetFootprint (s : CPU) (i : Nat) := Spills s 2 i ∨ resetFields i

structure ResetReturn (s a t : CPU) (ret : Nat) : Prop where
  path : ToolsTrace.LocalPath resetCode a t
  ready : ReadyToStep t
  rip : t.RIP = pcAt ret
  buf : PartialReply t []
  frame : Changed s.external t.external (resetFootprint s)
  regs : gpr t = gpr s

theorem Descriptor.reset (h : Descriptor s) (room : ToolsShared.Room s)
    (ptr : gpr s 7 = 0x10000c000) (call : ToolsTrace.Pushed s a 0x1010 (pcAt ret))
    (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ t, ResetReturn s a t ret := by
  have sp := room.push
  unfold ToolsShared.Room at room
  have stk : (pushAddr a).toNat = (pushAddr s).toNat - 8 := by
    rw [pushAddr,call.sp,sub_nat (by change 8 ≤ _; omega)]
    rfl
  have ca : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [call.mem]; exact change _ _ _ (by omega)
  have ha : Descriptor a := h.move ca (by unfold SpanAt; intros; omega)
  have entry : Binary.Site resetCode a 0x1010 := ⟨call.ready,call.rip,wide,ha.image.code resetFound⟩
  obtain ⟨b,push⟩ := ToolsTrace.pushReg entry (ha.image.write (.inr (by omega)))
    0x1011 5 1 (push_r64_effect_step_data 0x100001010 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001010 0x55 (by decide)) rfl rfl rfl
  have cb : Changed a.external b.external (SpanAt (pushAddr a) 8) := by
    rw [push.mem]; exact change _ _ _ (by omega)
  have hb : Descriptor b := ha.move cb (by unfold SpanAt; intros; omega)
  obtain ⟨c,mid,last,regs,cc,buf⟩ := clearFields
    ⟨push.ready,push.rip,wide,hb.image.code resetFound⟩ hb
    ((push.keep 7 (by decide)).trans ((call.keep 7 (by decide)).trans ptr))
  have pos : stackPtr c = pushAddr a := by
    change gpr c 4 = _
    rw [regs]; exact push.sp
  have outside (x : Word) (lo : 0x103ef0000 ≤ x.toNat) (hi : x.toNat+8 ≤ 0x103ff0000) :
      memLoad c.external x 64 = memLoad b.external x 64 := by
    have count : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    exact cc.load _ _ (by omega) (by unfold resetFields SpanAt; intros; omega)
  have top : stackTop c = gpr s 5 := by
    change memLoad c.external (stackPtr c) 64 = _
    rw [pos,outside _ (by omega) (by omega),push.slot,call.keep 5 (by decide)]
  obtain ⟨d,ready,ip,pop⟩ := ToolsTrace.popReg last
    (buf.image.read (.inr (by rw [pos]; omega))) 0x1024 5 1
    (pop_r64_effect_step_data 0x100001023 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001023 0x5d (by decide)) rfl rfl rfl
  have hd := buf.same pop.mem
  have site : Binary.Site resetCode d 0x1024 := ⟨ready,ip,wide,hd.image.code resetFound⟩
  have pos' : stackPtr d = pushAddr s := by
    have popped : stackPtr d = stackPtr c + 8 := pop.rsp
    rw [popped,pos,pushAddr,BitVec.sub_add_cancel,call.sp]
  have pc : stackTop d = pcAt ret := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pos',pop.mem,outside _ (by omega) (by omega),
      cb.load _ _ (by omega) (by unfold SpanAt; intros; omega),call.slot]
  obtain ⟨t,out⟩ := ToolsTrace.ret site
    (hd.image.read (.inr (by rw [pos']; omega))) (by rw [pc]; exact low) rfl rfl
  have resumed := out.rip.trans pc
  have enter : Member resetCode a := by rw [Member,entry.rip]; decide
  have leave : Member resetCode c := by rw [Member,last.rip]; decide
  have back : Member resetCode d := by rw [Member,site.rip]; decide
  have step := out.trace (by rw [resumed]; exact call.resume)
  refine ⟨t,.cons enter push.trace (mid.join (.cons leave pop.trace (.cons back step (.nil _)))),
    out.ready,resumed,hd.same out.mem,?_,?_⟩
  · rw [out.mem,pop.mem]
    exact (ca.widen (Q := resetFootprint s)
      (by unfold resetFootprint Spills SpanAt; intros; omega)).trans
      ((cb.widen (by unfold resetFootprint Spills SpanAt; intros; omega)).trans
        (cc.widen (fun _ h => Or.inr h)))
  · funext i
    by_cases rsp : i = 4
    · subst i
      change stackPtr t = stackPtr s
      rw [out.rsp,pos',pushAddr,BitVec.sub_add_cancel]
    have ne : i ∉ ([4] : List Reg) := by simpa using rsp
    rw [out.keep i ne]
    by_cases rbp : i = 5
    · subst i
      exact pop.set.trans top
    rw [pop.keep i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨rsp,rbp⟩),regs,setReg,ite_eq_right rbp,
      push.keep i ne,call.keep i ne]

end JobChannel.HTTPS.Agent.ProcessResults
