import Harness.Proofs.ProcessToolsMainPayload
import Harness.Proofs.ProcessResultsResetReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Controller (word natWord natWord32 widen32 shrink32 ReplyHead)
open ToolsShared ToolsArgs
open ProcessResults (Descriptor PartialReply resetFields resetFootprint)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t origin : CPU} {r : ReplyHead} {body : Bytes}

private theorem at1a6 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x1a6) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x1ad ∧
      gpr t = setReg (gpr s) 7 (0x10000c000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ad
    (lea_r64_effect_step 0x1000001a6 0x48 (by decide) 7 (.rip 0xbe53) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000001a6 0x48 (by decide) 7 (.rip 0xbe53) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem call1ad (h : Binary.Site ToolsElf.inputCode s 0x1ad)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1010 (pcAt 0x1b2) :=
  ToolsTrace.direct h room 0x1010 0x1b2 0xe5e rfl rfl rfl rfl (by decide)

private theorem at1b2 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x1b2)
    (read : DataReadable s (gpr s 5 + (-0x2d#64)) 1) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x1b6 ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-0x2d#64)) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b6
    (movzx_r32_m8_effect_step_data 0x1000001b2 7 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000001b2 7 (.base 5 (.d8 0xd3)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1b6 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x1b6) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x1b9 ∧
      gpr t = setReg (gpr s) 6 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b9
    (mov_r32_r32_rex_effect_step 0x1000001b6 0x44 0xfe (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x1000001b6 0x44 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem initialDescriptor (loaded : Loaded s.external) (data : DataWords s.external) :
    Descriptor s := by
  have ptr : ToolsEffects.fileWord 0xc000 = 0x10002c200 := by decide +kernel
  have cap : ToolsEffects.fileWord 0xc010 = 0x4001 := by decide +kernel
  have base := data 0xc000 (by decide) (by decide)
  have size := data 0xc010 (by decide) (by decide)
  rw [ptr] at base
  rw [cap] at size
  exact ⟨loaded,base,size⟩

theorem descriptorSame (h : Descriptor s) (mem : t.external = s.external) : Descriptor t :=
  ⟨by rw [mem]; exact h.image,by rw [mem]; exact h.ptr,by rw [mem]; exact h.cap⟩

private theorem at196 (h : ToolsTrace.Cursor ToolsElf.inputCode origin s 0x196) :
    ∃ t, ToolsTrace.Cursor ToolsElf.inputCode origin t 0x1a6 ∧ gpr t = setReg (gpr s) 9 1 := by
  obtain ⟨a,p,e⟩ := ToolsTrace.exec h 0x19c
    (mov_r32_imm32_rex_effect_step 0x100000196 0x41 0xb9 (by decide) (by decide) 1)
    (mov_r32_imm32_rex_effect_exact 0x100000196 0x41 0xb9 (by decide) (by decide) 1)
    h.rip rfl rfl rfl rfl
  have ga : gpr a = setReg (gpr s) 9 1 := by
    refine written (t := a) (s := s) (d := 9) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl
  obtain ⟨b,q,f⟩ := ToolsTrace.exec p 0x1a0
    (cmp_r32_imm8_rex_effect_step 0x10000019c 0x41 0xf9 1 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x10000019c 0x41 0xf9 1 (by decide) (by decide) (by decide))
    p.rip rfl rfl rfl rfl
  have gb : gpr b = gpr a :=
    funext fun j => f.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have test : cond b 5 = false := by
    have flags : CoreTransfer.status b = cmpSpec (dword a 9) 1 := sameFlags f.flags
    rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF,dword,ga]
    rfl
  obtain ⟨t,k,g⟩ := ToolsTrace.exec q 0x1a6
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001a0)
      (jcc_rel32_effect_step 0x1000001a0 5 0xfffffeaa)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001a0)
      (jcc_rel32_effect_exact 0x1000001a0 5 0xfffffeaa)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    q.rip rfl rfl rfl (by
      change (if cond b 5 then pcAt 0x50 else pcAt 0x1a6) = _
      rw [ite_eq_right (by rw [test]; decide)])
  have gt : gpr t = gpr b :=
    funext fun j => g.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  exact ⟨t,k,gt.trans (gb.trans ga)⟩

private theorem resetBuffer (loop : PayloadLoop s r r.size) (desc : Descriptor s)
    (input : Resident s.external 0x10001c0d0 body) (length : body.length = r.size) :
    ∃ t, Path OffGate s t ∧ Binary.Site ToolsElf.inputCode t 0x1b2 ∧ PartialReply t [] ∧
      Registers t ∧ gpr t 14 = 1 ∧ gpr t 15 = word r.size ∧
      Resident t.external 0x103feff83 r.bytes ∧ Resident t.external 0x10001c0d0 body := by
  obtain ⟨a,p,reg,flag,size⟩ := payloadDone loop
  obtain ⟨b,q,gb⟩ := at196 p
  obtain ⟨c,k,gc⟩ := at1a6 q
  rw [gb] at gc
  have dc := descriptorSame desc k.mem
  have frame : Registers c := reg.same (k.mem.trans p.mem.symm)
    (congrFun gc 4) (congrFun gc 5) (congrFun gc 13) (congrFun gc 12)
  have room : ToolsShared.Room c := by rw [ToolsShared.Room,frame.sp]; decide
  obtain ⟨d,call⟩ := call1ad k.toSite (dc.image.write (by rw [pushAddr,frame.sp]; unfold Area; decide))
  obtain ⟨t,back⟩ := dc.reset room (congrFun gc 7) call (by decide)
  have site : Binary.Site ToolsElf.inputCode t 0x1b2 := ⟨back.ready,back.rip,wide,back.buf.image.code ToolsElf.inputFound⟩
  have away : OffGate c := by rw [OffGate,k.rip]; decide
  have path : Path OffGate s t :=
    (Path.early (.ofLocal k.route)).join (.cons away call.trace (.early (.ofLocal back.path)))
  have changes : ∀ j, resetFootprint c j →
      (0x103feff70 ≤ j ∧ j < 0x103feff80) ∨ (0x10000c008 ≤ j ∧ j < 0x10000c01c) := by
    intro j changeAt
    unfold resetFootprint resetFields Spills SpanAt at changeAt
    rw [frame.sp] at changeAt
    change (0x103feff80 ≤ j+2*8 ∧ j < 0x103feff80) ∨
      (0x10000c008 ≤ j ∧ j < 0x10000c008+8) ∨ (0x10000c018 ≤ j ∧ j < 0x10000c018+4) at changeAt
    omega
  have diff := back.frame.widen changes
  have outer : Outer t :=
    ⟨back.buf.image,(congrFun back.regs 4).trans frame.sp,(congrFun back.regs 5).trans frame.bp,
      frame.ret.keep diff (by intros; omega),frame.argv.kept diff (by intros; omega)⟩
  have regs : Registers t := ⟨outer,(congrFun back.regs 13).trans frame.cap,
    (congrFun back.regs 12).trans frame.base⟩
  have hb : Resident c.external 0x103feff83 r.bytes := by rw [k.mem]; exact loop.header
  have data : Resident c.external 0x10001c0d0 body := by rw [k.mem]; exact input
  have addr : (0x103feff83 : Word).toNat = 0x103feff83 := rfl
  have buf : (0x10001c0d0 : Word).toNat = 0x10001c0d0 := rfl
  have upper : r.size ≤ 65536 := by
    have valid := (ToolsElf.headerDecision r).mp loop.accepted
    simp only [Harness.Pipe.accepts,JobChannel.fits,Harness.argsMax] at valid
    exact (of_decide_eq_true valid).2.2
  have eq := back.regs.trans gc
  exact ⟨t,path,site,back.buf,regs,(congrFun eq 14).trans flag,(congrFun eq 15).trans size,
    diff.bytes hb (by rw [r.length]; omega) (by rw [r.length]; intros; omega),
    diff.bytes data (by omega) (by intros; omega)⟩

theorem invokeReady (loop : PayloadLoop s r r.size) (desc : Descriptor s)
    (input : Resident s.external 0x10001c0d0 body) (length : body.length = r.size) :
    ∃ t, Path OffGate s t ∧ Binary.Site ToolsElf.inputCode t 0x1b9 ∧ PartialReply t [] ∧
      Registers t ∧ gpr t 14 = 1 ∧ (dword t 7).toNat = r.tag.toNat ∧
      (dword t 6).toNat = body.length ∧ body.length ≤ 65536 ∧
      Resident t.external 0x10001c0d0 body := by
  obtain ⟨a,path,site,buf,regs,flag,size,header,data⟩ := resetBuffer loop desc input length
  have tag := (r.decode header).1
  have addr : gpr a 5 + (-0x2d#64) = 0x103feff83 := by rw [regs.bp]; rfl
  obtain ⟨b,p,gb⟩ := at1b2 site.tracked (regs.loaded.read (by rw [addr]; unfold Area; decide))
  rw [addr,tag] at gb
  obtain ⟨t,q,gt⟩ := at1b6 p
  have len : dword b 15 = Controller.word32 r.size := by
    have eq : gpr b 15 = gpr a 15 := congrFun gb 15
    rw [dword,eq,size,shrink32 r.small]
  rw [len,widen32 r.small,gb] at gt
  have ready := regs.same q.mem (congrFun gt 4) (congrFun gt 5)
    (congrFun gt 13) (congrFun gt 12)
  refine ⟨t,path.join (.early (.ofLocal q.route)),q.toSite,buf.same q.mem,ready,
    (congrFun gt 14).trans flag,?_,?_,?_,?_⟩
  · have eq : gpr t 7 = r.tag.toBitVec.setWidth 64 := congrFun gt 7
    have bound := r.tag.toNat_lt
    rw [dword,eq,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
      show r.tag.toBitVec.toNat = r.tag.toNat by rfl]
    omega
  · have eq : gpr t 6 = word r.size := congrFun gt 6
    rw [dword,eq,shrink32 r.small,natWord32 r.small,length]
  · have valid := (ToolsElf.headerDecision r).mp loop.accepted
    simp only [Harness.Pipe.accepts,JobChannel.fits,Harness.argsMax] at valid
    rw [length]
    exact (of_decide_eq_true valid).2.2
  · rw [q.mem]
    exact data

end JobChannel.HTTPS.Agent.ProcessTools.Main
