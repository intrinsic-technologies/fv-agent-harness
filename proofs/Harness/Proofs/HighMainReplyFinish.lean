import Harness.Proofs.HighMainReplyProtectedSpec
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.HighMainCallsProtectedSpec
import Harness.Proofs.HighMainRejectProtectedSpec
import Harness.Proofs.HighMainCallsSpec
import Harness.Proofs.HighMainRejectSpec
import Harness.Proofs.ProcessHighDeliverProtectedSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Code
open History.Machine (Space HighFinished ProtectedFinished)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s : X86.State σ}

private theorem startHeader (h : At s 0x49e9) :
    ∃ t, ProtectedPath s t 0x49ec ∧ gpr t = setReg (gpr s) 8 0 := by
  obtain ⟨t,p,g⟩ := (ProtectedPath.start h).edit (op := op49e9 h.wide) 0x49ec 8
    ((dword s 8 ^^^ dword s 8).setWidth 64) (pinned49e9 h.wide) h.ip rfl rfl
  rw [BitVec.xor_self] at g
  exact ⟨t,p,g⟩

variable [DataModel σ]

private theorem testMode (h : At s 0x4ba2) (r : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, ProtectedPath s t (if dword s 0 = 0 then 0x4baa else 0x4c0a) ∧
      gpr t = setReg (gpr s) 10 (turns s) := by
  obtain ⟨a,pa,ga,f⟩ := (ProtectedPath.start h).plain (op := op4ba2 h.wide) 0x4ba4
    (pinned4ba2 h.wide) h.ip rfl rfl
  have rd : DataReadable a (gpr a 5 + (-72#64)) 8 := by rw [ga]; exact r.of_external_eq pa.mem
  obtain ⟨b,pb,gb,g⟩ := pa.editEffect (op := op4ba4 h.wide) 0x4ba8 10
    (turns a) (pinned4ba4 h.wide) ⟨pa.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op4ba8 h.wide) 0x4c0a 0x4baa 5
    (pinned4ba8 h.wide) pb.ip rfl rfl
  have flags : CoreTransfer.status b = CoreTransfer.status a :=
    g.agrees.agree .flags (by change _ ∉ [Component.reg 10,.rip]; decide) rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := f.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,flags,z,BitVec.and_self] at pt
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not] at pt
  have same : turns a = turns s := by rw [turns,turns,pa.mem,ga]
  exact ⟨t,pt,by rw [gt,gb,same,ga]⟩

private theorem testTurn (h : At s 0x4baa)
    (start : DataReadable s (gpr s 5 + (-64#64)) 8)
    (blocked : DataReadable s (gpr s 5 + (-41#64)) 1) :
    ∃ t, ProtectedPath s t (if dword s 10 + 1 = 0xffffffff then 0x4bbf else 0x49e9) ∧
      dword t 10 = dword s 10 + 1 ∧ gpr t 9 = began s ∧ low t 13 = flag s ∧
      Keep s t [9,10,13] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4baa h.wide) 0x4bad 10
    ((dword s 10 + 1).setWidth 64) (pinned4baa h.wide) h.ip rfl rfl
  have amount : dword a 10 = dword s 10 + 1 := by
    rw [dword,ga,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  obtain ⟨b,pb,gb,f⟩ := pa.plain (op := op4bad h.wide) 0x4bb1
    (pinned4bad h.wide) pa.ip rfl rfl
  have bp : gpr b 5 = gpr s 5 := by rw [gb,ga]; rfl
  have rd : DataReadable b (gpr b 5 + (-64#64)) 8 := by rw [bp]; exact start.of_external_eq pb.mem
  obtain ⟨c,pc,gc,g⟩ := pb.editEffect (op := op4bb1 h.wide) 0x4bb5 9
    (began b) (pinned4bb1 h.wide) ⟨pb.ip,rd⟩ rfl rfl
  have cp : gpr c 5 = gpr s 5 := by rw [gc]; exact bp
  have rc : DataReadable c (gpr c 5 + (-41#64)) 1 := by rw [cp]; exact blocked.of_external_eq pc.mem
  obtain ⟨d,pd,gd,k⟩ := pc.editEffect (op := op4bb5 h.wide) 0x4bb9 13
    (mergeGPR 8 (flag c) (gpr c 13)) (pinned4bb5 h.wide) ⟨pc.ip,rc⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op4bb9 h.wide) 0x49e9 0x4bbf 5
    (pinned4bb9 h.wide) pd.ip rfl rfl
  have cmp : CoreTransfer.status b = cmpSpec (dword a 10) 0xffffffff := sameFlags f.flags
  have f1 : CoreTransfer.status c = CoreTransfer.status b :=
    g.agrees.agree .flags (by change _ ∉ [Component.reg 9,.rip]; decide) rfl
  have f2 : CoreTransfer.status d = CoreTransfer.status c :=
    k.agrees.agree .flags (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
  rw [CoreTransfer.cond,condHolds_5,f2,f1,cmp,cmpSpec_ZF,amount] at pt
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not] at pt
  have restored : began b = began s := by rw [began,began,bp,pb.mem]
  have disabled' : flag c = flag s := by rw [flag,flag,cp,pc.mem]
  refine ⟨t,pt,?_,?_,?_,?_⟩
  · rw [dword,gt,gd,gc,gb]; exact amount
  · rw [gt,gd,gc,restored]; rfl
  · rw [low,gt,gd,disabled']; exact setWidth_mergeGPR8 _ _
  · intro i ok
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2.1,ite_eq_right ok.2.2]

variable [StackModel σ]

private theorem leaveSuccess (h : At s 0x4c0a) :
    ∃ t, ProtectedPath s t 0x4bd3 ∧ gpr t = setReg (gpr s) 13 0 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4c0a h.wide) 0x4c0d 13
    ((dword s 13 ^^^ dword s 13).setWidth 64) (pinned4c0a h.wide) h.ip rfl rfl
  rw [BitVec.xor_self] at ga
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op4c0d h.wide) 0x4bd3
    (pinned4c0d h.wide) pa.ip rfl rfl
  exact ⟨t,pt,gt.trans ga⟩

end

variable {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop}

private structure FinishSteps (R : Slot.CPU → Slot.CPU → Prop) : Prop where
  join : ∀ {a b c}, R a b → R b c → R a c
  path : ∀ {a b}, ProtectedWalk a b → R a b
  invoke : ∀ {a : Slot.CPU}, Saved a 0x4b9d 1 [] → Launch.Machine.srcEnd + 8 ≤ (stackPtr a).toNat →
    ∃ b, R a b ∧ Code.Invoke a b 0x2f48 0x4ba2 0 ∧ Keep a b [4]
  check : ∀ {a : Slot.CPU}, Binary.Site History.finishedCode a 0x2f48 →
    ToolsArgs.LibLayout History.finishedCode a →
    History.statePtr.toNat + 4 ≤ (pushAddr a).toNat → DataReadable a History.statePtr 4 →
    ∀ book : History.State, memLoad a.external History.statePtr 32 = book.mode.word →
    stackTop a = pcAt 0x4ba2 → Launch.Machine.srcEnd ≤ (pushAddr a).toNat →
    ∃ b, ToolsArgs.Returned History.finishedCode a b (ToolsArgs.libSpill a)
      (if History.finished book then 1 else 0) ∧ R a b

variable {R : Slot.CPU → Slot.CPU → Prop}

private theorem readMode (steps : FinishSteps R)
    (h : Output root s key loop) (here : At s 0x4b9d) :
    ∃ t, R s t ∧ Stable s t ∧ Output root t key loop ∧ At t 0x4ba2 ∧
      gpr t 0 = (if History.finished loop.history then 1 else 0) := by
  have stack := h.ctx.stack
  obtain ⟨a,cert,call,keep⟩ := steps.invoke (h.ctx.base.saved here (by decide))
    (by change 0x103ef1000 + 8 ≤ _; omega)
  have size := call.distance
  have area : Space a 8 := by unfold Space; omega
  have off := area.push (Nat.le_refl _)
  have data := h.ctx.history.move call.delta call.frame.mapped (by omega)
  have site : Binary.Site History.finishedCode a 0x2f48 :=
    ⟨call.frame.ready,call.frame.rip,call.frame.wide,data.layout.code History.finishedFound⟩
  have target : (stackTop a).toNat < memoryLimit Slot.Mem := by
    rw [call.frame.bank.top]
    exact Nat.lt_of_lt_of_le (by decide : (pcAt 0x4ba2).toNat < 0x100100000) call.frame.wide
  obtain ⟨t,ret,done⟩ := steps.check site
    (data.layout.lib area target History.finishedFound)
    (by change 0x100166694 + 4 ≤ _; omega)
    (data.layout.read (.inl (.inl (by decide)))) loop.history data.rep.state call.frame.bank.top
    (by change 0x103ef1000 ≤ _; omega)
  have d := Binary.store (s := a) (t := t) (x := pushAddr a) (v := gpr a 5) ret.mem (by omega)
  have ch : Binary.Change s t (pushAddr a).toNat (stackPtr s).toNat :=
    (call.delta.expand (by omega) (Nat.le_refl _)).then (d.expand (Nat.le_refl _) (by omega))
  have saved : Kept s t := fun r ok =>
    (ret.saved r ok).trans (keep _ ((show ∀ r ∈ preserved, r ∉ [4] by decide) r ok))
  have map := ch.mapped here.mapped (by rw [ServiceElf.address,ServiceElf.width]; change 0x100000000 + 159083 ≤ _; omega) (by omega)
  have ctx := h.ctx.stackWrite ch map (ret.sp.trans call.sp) (saved _ (by decide))
    (by change 0x103ef1000 ≤ _; omega) (by rw [←h.ctx.base.dist]; omega)
  have stable : Stable s t := fun x range => ch.other x (.inl (by omega))
  exact ⟨t,steps.join cert done,stable,h.move ctx (saved _ (by decide)) saved
    (.ofChange ch (Nat.le_refl _)),⟨map,ret.ready,here.wide,ret.rip.trans call.frame.bank.top⟩,ret.value⟩

private theorem modeBranch (h : Output root s key loop) (here : At s 0x4ba2)
    (answer : gpr s 0 = (if History.finished loop.history then 1 else 0)) :
    ∃ t, ProtectedWalk s t ∧ t.external = s.external ∧
      if History.finished loop.history then Cleaning root t 0 else
        Output root t key loop ∧ At t 0x4baa ∧ (dword t 10).toNat + 1 = loop.turn := by
  obtain ⟨a,pa,ga⟩ := testMode here (h.ctx.localPerm (n := 72) (len := 8) (by decide)).1
  have keep : Kept s a := by
    intro i ok
    rw [ga,setReg,ite_eq_right ((show ∀ r ∈ preserved, r ≠ 10 by decide) i ok)]
  have ctx := h.ctx.path pa.forget (by rw [ga]; rfl) (keep _ (by decide))
  have moved := h.move ctx (keep _ (by decide)) keep (fun _ _ => by rw [pa.mem])
  cases done : History.finished loop.history with
  | true =>
    rw [done,ite_eq_left rfl] at answer
    rw [dword,answer,ite_eq_right (by decide)] at pa
    obtain ⟨t,pt,gt⟩ := leaveSuccess pa.toAt
    have last := ctx.path pt.forget (by rw [gt]; rfl) (by rw [gt]; rfl)
    exact ⟨t,pa.safe.join pt.safe,pt.mem.trans pa.mem,last.cleanup pt.toAt (n := 0) (by rw [gt]; rfl)⟩
  | false =>
    rw [done,ite_eq_right (by decide)] at answer
    rw [dword,answer,ite_eq_left (by decide)] at pa
    have eq : dword a 10 = (turns s).setWidth 32 := by rw [dword,ga]; rfl
    exact ⟨a,pa.safe,pa.mem,show Output root a key loop ∧ _ from
      ⟨moved,pa.toAt,by rw [eq,h.turn]⟩⟩

private theorem loopBranch (steps : FinishSteps R) (h : Output root s key loop) (here : At s 0x4baa)
    (next : (dword s 10).toNat + 1 = loop.turn) :
    ∃ t, R s t ∧ t.external = s.external ∧
        Code.Header root t key loop ∧ Code.Prefix .requestHead t [] := by
  obtain ⟨a,pa,turn,time,flag,keep⟩ := testTurn here
    (h.ctx.localPerm (n := 64) (len := 8) (by decide)).1
    (h.ctx.localPerm (n := 41) (len := 1) (by decide)).1
  have limit := h.bound
  unfold allowance at limit
  have num : (dword s 10 + 1).toNat = loop.turn := by
    rw [BitVec.toNat_add,show (1 : BitVec 32).toNat = 1 by rfl]; omega
  have same : dword s 10 + 1 = 0xffffffff ↔ loop.turn = 0xffffffff := by
    rw [←BitVec.toNat_inj,num]; rfl
  simp only [same] at pa
  have ctx := h.ctx.kept pa.forget keep (by decide) (by decide)
  have top : loop.turn ≠ 0xffffffff := by omega
  rw [ite_eq_right top] at pa
  obtain ⟨t,pt,gt⟩ := startHeader pa.toAt
  have ct := ctx.path pt.forget (by rw [gt]; rfl) (by rw [gt]; rfl)
  refine ⟨t,steps.path (pa.safe.join pt.safe),pt.mem.trans pa.mem,?_⟩
  refine ⟨⟨ct,⟨h.limit,h.bound⟩,?_,?_,?_,?_,?_,?_⟩,
    Code.Prefix.empty pt.toAt (by rw [Port.used,dword,gt]; rfl) (by change 0 < 5; decide)⟩
  · have v := (congrArg BitVec.toNat (keep.dword 12 (by decide))).trans h.credit
    rw [dword,gt]; exact v
  · rw [gt]; exact (congrArg BitVec.toNat time).trans h.time
  · rw [dword,gt]; exact (congrArg BitVec.toNat turn).trans num
  · rw [low,gt]; exact flag.trans h.unavailable
  · rw [dword,gt]; exact (keep.dword _ (by decide)).trans h.cap
  · rw [gt]; exact (keep _ (by decide)).trans h.query

private theorem finishWith (steps : FinishSteps R) (out : Output root s key loop) (here : At s 0x4b9d) :
    ∃ u, R s u ∧ Stable s u ∧
      if History.finished loop.history then Cleaning root u 0
      else Code.Header root u key loop ∧ Code.Prefix .requestHead u [] := by
  obtain ⟨a,first,stable,moved,atTest,value⟩ := readMode steps out here
  obtain ⟨b,second,mem,branch⟩ := modeBranch moved atTest value
  have both := steps.join first (steps.path second)
  split at branch
  · rename_i done
    refine ⟨b,both,?_,?_⟩
    · intro p range
      rw [mem]
      exact stable p range
    · rw [ite_eq_left done]
      exact branch
  · rename_i more
    obtain ⟨t,third,same,result⟩ := loopBranch steps branch.1 branch.2.1 branch.2.2
    refine ⟨t,steps.join both third,?_,?_⟩
    · intro p range
      rw [same,mem]
      exact stable p range
    · rw [ite_eq_right more]
      exact result

theorem replyFinish (calls : Calls) (check : HighFinished) : ReplyFinish := by
  intro root s key loop out here
  refine finishWith (R := CertWalk) ?_ out here
  refine ⟨fun p q => p.join q,fun p => p.walk,?_,?_⟩
  · intro a frame _
    exact calls.finishedCall (n := 0) frame
  · intro a site layout low rd book rep ra _
    exact check site layout low rd book rep ra

theorem protectedReplyFinish (calls : ProtectedCalls) (check : ProtectedFinished) :
    ProtectedReplyFinish := by
  intro root s key loop out here
  refine finishWith (R := ProtectedWalk) ?_ out here
  refine ⟨fun p q => p.join q,fun p => p,?_,?_⟩
  · intro a frame stack
    exact calls.finishedCall (n := 0) frame stack
  · intro a site layout low rd book rep ra high
    exact check site layout low rd book rep ra high

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
