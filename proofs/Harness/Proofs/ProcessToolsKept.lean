import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs ToolsShared
open ToolsElf (dispatchCode dispatchFound)
open Harness.Spec.Headline

namespace Dispatch
variable {s t : CPU} {i j : Nat}

private theorem keep18b4 (h : Binary.Site dispatchCode s 0x18b4) :
    ∃ t, Single s t 0x18b6 ∧
      gpr t = setReg (gpr s) 2 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := single h 0x18b6
    (mov_r32_r32_effect_step 0x1000018b4 0xf2 (by decide))
    (mov_r32_r32_effect_exact 0x1000018b4 0xf2 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem keep18b6 (h : Binary.Site dispatchCode s 0x18b6) :
    ∃ t, Single s t 0x18b8 ∧
      gpr t = setReg (gpr s) 3 ((dword s 7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := single h 0x18b8
    (mov_r32_r32_effect_step 0x1000018b6 0xfb (by decide))
    (mov_r32_r32_effect_exact 0x1000018b6 0xfb (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem keep18b8 (h : Binary.Site dispatchCode s 0x18b8) :
    ∃ t, Single s t 0x18bf ∧
      gpr t = setReg (gpr s) 6 (0x10001c0d0) := by
  obtain ⟨t,go,e⟩ := single h 0x18bf
    (lea_r64_effect_step 0x1000018b8 0x48 (by decide) 6 (.rip 0x1a811) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000018b8 0x48 (by decide) 6 (.rip 0x1a811) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem keep18bf (h : Binary.Site dispatchCode s 0x18bf) :
    ∃ t, Single s t 0x18c6 ∧
      gpr t = setReg (gpr s) 1 (0x10002c0d0) := by
  obtain ⟨t,go,e⟩ := single h 0x18c6
    (lea_r64_effect_step 0x1000018bf 0x48 (by decide) 1 (.rip 0x2a80a) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000018bf 0x48 (by decide) 1 (.rip 0x2a80a) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem keep18c6 (h : Binary.Site dispatchCode s 0x18c6) :
    ∃ t, Single s t 0x18cd ∧
      gpr t = setReg (gpr s) 8 (0x100040220) := by
  obtain ⟨t,go,e⟩ := single h 0x18cd
    (lea_r64_effect_step 0x1000018c6 0x4c (by decide) 0 (.rip 0x3e953) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000018c6 0x4c (by decide) 0 (.rip 0x3e953) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem keep18cd (h : Binary.Site dispatchCode s 0x18cd) :
    ∃ t, Single s t 0x18d4 ∧
      gpr t = setReg (gpr s) 9 (0x100030210) := by
  obtain ⟨t,go,e⟩ := single h 0x18d4
    (lea_r64_effect_step 0x1000018cd 0x4c (by decide) 1 (.rip 0x2e93c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000018cd 0x4c (by decide) 1 (.rip 0x2e93c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

theorem parserCallRegsKept (p : Binary.Site dispatchCode s 0x18b4) :
    ∃ t, Cursor dispatchCode s t 0x18d4 ∧ ParserRoute s t ∧
      gpr t 7 = gpr s 7 ∧
      gpr t 6 = 0x10001c0d0 ∧
      gpr t 2 = (dword s 6).setWidth 64 ∧
      gpr t 1 = 0x10002c0d0 ∧
      gpr t 8 = 0x100040220 ∧
      gpr t 9 = 0x100030210 ∧
      gpr t 3 = (dword s 7).setWidth 64 ∧
      stackPtr t = stackPtr s ∧
      gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := keep18b4 p
  obtain ⟨b,pb,eb⟩ := keep18b6 pa.toSite
  obtain ⟨c,pc,ec⟩ := keep18b8 pb.toSite
  obtain ⟨d,pd,ed⟩ := keep18bf pc.toSite
  obtain ⟨e,pe,ee⟩ := keep18c6 pd.toSite
  obtain ⟨f,pf,ef⟩ := keep18cd pe.toSite
  have path : ParserRoute s f :=
    .cons (by rw [p.rip]; decide) pa.trace <|
    .cons (by rw [pa.rip]; decide) pb.trace <|
    .cons (by rw [pb.rip]; decide) pc.trace <|
    .cons (by rw [pc.rip]; decide) pd.trace <|
    .cons (by rw [pd.rip]; decide) pe.trace <|
    .cons (by rw [pe.rip]; decide) pf.trace (.nil _)
  have order : LocalPath dispatchCode s f :=
    .cons (by rw [Member,p.rip]; decide) pa.trace.next <|
    .cons (by rw [Member,pa.rip]; decide) pb.trace.next <|
    .cons (by rw [Member,pb.rip]; decide) pc.trace.next <|
    .cons (by rw [Member,pc.rip]; decide) pd.trace.next <|
    .cons (by rw [Member,pd.rip]; decide) pe.trace.next <|
    .cons (by rw [Member,pe.rip]; decide) pf.trace.next (.nil _)
  refine ⟨f,⟨pf.toSite,order,by rw [pf.mem,pe.mem,pd.mem,pc.mem,pb.mem,pa.mem]⟩,path,?_⟩
  have sp : gpr f 4 = gpr s 4 := by rw [ef,ee,ed,ec,eb,ea]; rfl
  simp only [dword,ef,ee,ed,ec,eb,ea,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,sp,rfl⟩

end Dispatch

variable {s t a : CPU} {f : Frame} {m : Mem} {r : KernelRun} {k j i : Nat}

private theorem tagForCall {tool : Tool} (layout : ObjectLayout s tool)
    (start : ArgWrites s tool 0 (initialData f.body) m) :
    memLoad m (slot s 60) 32 = tagWidth tool := by
  let t : CPU := {s with external := m}
  have w : ArgWrites s tool 0 (initialData f.body) t.external := start
  exact (layout.view (t := t) w).tagVal

def ParserArea (top j : Nat) : Prop :=
  (0x10000c0c0 ≤ j ∧ j < 0x10001c0d0) ∨
  (0x10002c0d0 ≤ j ∧ j < 0x100041000) ∨
  (0x103ef0000 ≤ j ∧ j < top)

private theorem parserWrites (call : Call s f) (writes : ParserWrites s m) :
    Changed s.external m (ParserArea (stackPtr s).toNat) := by
  have room : Room s := ⟨Nat.le_trans (by decide) call.low,call.high⟩
  have low := call.low
  have size : f.body.length ≤ 65536 := call.size
  have saves : Changed s.external (savedMemory s 6) (ParserArea (stackPtr s).toNat) :=
    (changeSaved room 6 (by decide)).widen (by
      intro j saved
      exact .inr (.inr (by unfold Spills at saved; omega)))
  rcases writes with early | tagged | ⟨tool,st,d,layout,steps⟩
  · rw [early]
    exact saves
  · rw [tagged]
    have pos := room.slot 60 (by decide)
    refine saves.trans ((changeTag room).widen ?_)
    intro j store
    unfold SpanAt at store
    exact .inr (.inr (by omega))
  · have beginArgs : ArgWrites s tool 0 (initialData f.body) (tagMemory s) :=
      .beginArgs call.len.symm (fun u hu => ((argsLayout call).load u hu).2)
    have tag := tagForCall (f := f) layout beginArgs
    have site : ParserSite s tool :=
      ⟨call.mem,low,call.high,call.target,(tagStored room call.mem).symm.trans tag,
       by rw [call.len]; exact size,call.input,call.first,call.second,call.val⟩
    refine saves.trans ((ledger site steps).writes.widen ?_)
    intro j store
    rcases store with obj | out | stack
    · exact .inl obj
    · exact .inr (.inl out)
    · exact .inr (.inr (by omega))

theorem parseKept (call : Call a f) (site : Binary.Site toolArgsCode a 0x440)
    (saved : (gpr a 3).toNat = f.tag.toNat) (addr : stackTop a = pcAt 0x18d9) :
    ∃ u, ParserRoute a u ∧ ReadyToStep u ∧ u.RIP = stackTop a ∧
      stackPtr u = stackPtr a + 8 ∧ Verdict u f ∧
      gpr u 5 = gpr a 5 ∧ Changed a.external u.external (ParserArea (stackPtr a).toNat) := by
  have run := toolArgs_ret f (argsLayout call) site call.tag call.len
  rw [toolArgsBuffers_eq] at run
  obtain ⟨u,ret,writes,out⟩ := run
  rw [Option.isSome_map] at ret
  have delta := parserWrites call writes
  have mem := delta.live call.mem
  have src := call.body
  rw [call.input] at src
  have size : f.body.length ≤ 65536 := call.size
  have base : (0x10001c0d0 : Word).toNat = 0x10001c0d0 := rfl
  have input := delta.bytes src (by omega) (by unfold ParserArea; intros; omega)
  refine ⟨u,ret.route.resume (by rw [ret.rip,addr]; kernel_rfl),ret.ready,ret.rip,ret.sp,⟨mem,by rw [ret.saved 3 (by decide),saved],
    call.size,input,ret.value,?_⟩,ret.saved 5 (by decide),delta⟩
  intro action ok
  obtain ⟨one,two,val⟩ := out (ToolsArgs.outputs action) (by rw [ok]; rfl)
  rw [call.first] at one
  rw [call.second] at two
  rw [call.val] at val
  exact ⟨one.data,two.data,val.data⟩

theorem AtSetup.tracedSetupKept (p : AtSetup s f) :
    ∃ t a, Cursor dispatchCode s t 0x18d4 ∧ ParserRoute s t ∧ ToolsTrace.Pushed t a 0x440 (pcAt 0x18d9) ∧
      Call a f ∧ (gpr a 3).toNat = f.tag.toNat ∧ stackPtr t = stackPtr s ∧
      gpr a 5 = gpr s 5 ∧ Changed s.external a.external (ParserArea (stackPtr s).toNat) := by
  have l : Loaded s.external := p.mem
  obtain ⟨t,steps,route,tag,ptr,len,first,second,val,saved,sp,bp⟩ :=
    Dispatch.parserCallRegsKept ⟨p.ready,p.ip,by decide,l.code dispatchFound⟩
  have lo := p.low
  have hi := p.high
  have addr : (pushAddr t).toNat = (stackPtr s).toNat - 8 := by
    have eight : (8 : Word).toNat = 8 := rfl
    rw [pushAddr,sp,sub_nat (by omega),eight]
  have mem : Loaded t.external := steps.mem.symm ▸ l
  obtain ⟨a,call⟩ := Dispatch.call18d4 steps.toSite (mem.write (.inr (by omega)))
  have c : Changed t.external a.external (SpanAt (pushAddr t) 8) := by
    rw [call.mem]; exact change _ _ _ (by omega)
  have ptr' := (call.keep 6 (by decide)).trans ptr
  refine ⟨t,a,steps,route,call,⟨c.live mem,by rw [call.sp]; omega,by rw [call.sp]; omega,
    ?_,?_,?_,p.size,?_,ptr',(call.keep 1 (by decide)).trans first,
    (call.keep 8 (by decide)).trans second,(call.keep 9 (by decide)).trans val⟩,?_,sp,(call.keep 5 (by decide)).trans bp,?_⟩
  · change (memLoad a.external (stackPtr a) 64).toNat < _
    rw [call.sp,call.slot]; decide
  · rw [dword,call.keep 7 (by decide),tag]; exact p.tag
  · rw [dword,call.keep 2 (by decide),len,BitVec.toNat_setWidth,BitVec.toNat_setWidth,p.len]
    have small : f.body.length ≤ 65536 := p.size
    omega
  · have data := p.input
    rw [← steps.mem] at data
    rw [ptr']
    have small : f.body.length ≤ 65536 := p.size
    have base : (0x10001c0d0 : Word).toNat = 0x10001c0d0 := rfl
    exact c.bytes data (by omega) (by unfold SpanAt; intros; omega)
  · rw [call.keep 3 (by decide),saved,BitVec.toNat_setWidth,p.tag]
    have := f.tag.toNat_lt
    omega
  · have changed : Changed s.external a.external (SpanAt (pushAddr t) 8) := by
      rw [← steps.mem]
      exact c
    refine changed.widen ?_
    intro j store
    unfold SpanAt at store
    exact .inr (.inr (by omega))

theorem AtSetup.tracedKept (h : AtSetup s f) :
    ∃ u, ParserRoute s u ∧ ReadyToStep u ∧ u.RIP = pcAt 0x18d9 ∧ stackPtr u = stackPtr s ∧
      Verdict u f ∧
      gpr u 5 = gpr s 5 ∧ Changed s.external u.external (ParserArea (stackPtr s).toNat) := by
  obtain ⟨t,a,path,route,push,call,saved,sp,bp,early⟩ := h.tracedSetupKept
  have site : Binary.Site toolArgsCode a 0x440 :=
    ⟨push.ready,push.rip,wide,call.mem.code toolArgsFound⟩
  have addr : stackTop a = pcAt 0x18d9 := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [push.sp,push.slot]
  obtain ⟨u,run,ready,ret,rsp,result,frame,delta⟩ := parseKept call site saved addr
  refine ⟨u,route.join ((ParserRoute.one path.rip push.trace).join run),ready,?_,?_,result,frame.trans bp,?_⟩
  · exact ret.trans addr
  · rw [rsp,push.sp,pushAddr,BitVec.sub_add_cancel,sp]
  · have low := h.low
    have top : (stackPtr a).toNat = (stackPtr s).toNat - 8 := by
      have eight : (8 : Word).toNat = 8 := rfl
      rw [push.sp,pushAddr,sp,sub_nat (by omega),eight]
    refine early.trans (delta.widen ?_)
    intro j store
    unfold ParserArea at store ⊢
    omega

theorem Verdict.branchKept (v : Verdict s f) (ready : ReadyToStep s) (ip : s.RIP = pcAt 0x18d9) :
    ∃ m t, Dispatch.Single s m 0x18db ∧
      Dispatch.Single m t (if (prepare f).isSome then 0x18e1 else 0x199b) ∧
      Verdict t f ∧ (t.RIP = pcAt 0x18e1 → gpr t 0 = 1) ∧
      gpr t = gpr s := by
  obtain ⟨m,t,test,branch,_,regs⟩ :=
    Dispatch.testBranch ⟨ready,ip,wide,v.mem.code dispatchFound⟩
  have ram := branch.mem.trans test.mem
  have verdict : Verdict t f := by
    refine ⟨by rw [ram]; exact v.mem,by rw [regs]; exact v.tag,v.len,
      by rw [ram]; exact v.input,by rw [regs]; exact v.decision,?_⟩
    intro act h
    rw [ram]
    exact v.result _ h
  rw [dword,v.decision] at branch
  refine ⟨m,t,test,?_,verdict,?_,regs⟩
  · cases h : (prepare f).isSome <;> rw [h] at branch <;> exact branch
  · intro dispatch
    rw [verdict.decision]
    cases h : (prepare f).isSome with
    | false =>
      rw [h] at branch
      exact False.elim ((by decide : pcAt 0x18e1 ≠ pcAt 0x199b) (dispatch.symm.trans branch.rip))
    | true => rfl

end JobChannel.HTTPS.Agent.ProcessTools
