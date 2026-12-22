import Harness.Proofs.ProcessHighDeliverOps
import Harness.Proofs.HighTextProtectedFrame
import Harness.Proofs.ServiceHistoryQuoteSites

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open ServiceElf.Transport (CertWalk ProtectedWalk)
open Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

omit [DataModel σ] in
theorem step2f5b (h : PrivateCursor code a s 0x2f5b) :
    ∃ t, PrivateCursor code a t 0x2f5e ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f5b h.wide) h 0x2f5e (op2f5b h.wide).step (op2f5b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 5) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem saveFrame [StackModel σ] [Separate σ] (h : Binary.Site code s 0x2f5a) (st : Start s) :
    ∃ t, ProtectedSaving code s t 0x2f67 true 6 ∧ gpr t 5 = slotSP s 1 := by
  have p0 := protectedBeginSave (full := true) h st
  obtain ⟨t1,p1,_⟩ := p0.push (rawPin := pinned2f5a h.wide) found (by decide) rfl 0x2f5b 1
    (op2f5a h.wide).step (op2f5a h.wide).writes rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := step2f5b (PrivateCursor.start p1.toSite)
  have top := p1.sp
  have p1 := p1.bp pb gb
  obtain ⟨t2,p2,bp2⟩ := p1.push (rawPin := pinned2f5e h.wide) found (by decide) (p1.keep _ (by decide) (by decide)) 0x2f60 2
    (op2f5e h.wide).step (op2f5e h.wide).writes rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := p2.push (rawPin := pinned2f60 h.wide) found (by decide) (p2.keep _ (by decide) (by decide)) 0x2f62 2
    (op2f60 h.wide).step (op2f60 h.wide).writes rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := p3.push (rawPin := pinned2f62 h.wide) found (by decide) (p3.keep _ (by decide) (by decide)) 0x2f64 2
    (op2f62 h.wide).step (op2f62 h.wide).writes rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := p4.push (rawPin := pinned2f64 h.wide) found (by decide) (p4.keep _ (by decide) (by decide)) 0x2f66 2
    (op2f64 h.wide).step (op2f64 h.wide).writes rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := p5.push (rawPin := pinned2f66 h.wide) found (by decide) (p5.keep _ (by decide) (by decide)) 0x2f67 1
    (op2f66 h.wide).step (op2f66 h.wide).writes rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact top

theorem restoreFrame [StackModel σ] {rax rdx : Word}
    (p6 : ProtectedExit code s t 0x3035 true 6 m rax rdx) :
    ∃ u, Back s u rax rdx ∧ u.external = m ∧ CertWalk s u ∧
      (PrivatePC (stackTop s) → ProtectedWalk s u) := by
  obtain ⟨t5,p5⟩ := p6.pop (rawPin := pinned3035 p6.wide) (by decide) 0x3036 1
    (op3035 p6.wide).step (op3035 p6.wide).writes rfl rfl rfl
  obtain ⟨t4,p4⟩ := p5.pop (rawPin := pinned3036 p5.wide) (by decide) 0x3038 2
    (op3036 p5.wide).step (op3036 p5.wide).writes rfl rfl rfl
  obtain ⟨t3,p3⟩ := p4.pop (rawPin := pinned3038 p4.wide) (by decide) 0x303a 2
    (op3038 p4.wide).step (op3038 p4.wide).writes rfl rfl rfl
  obtain ⟨t2,p2⟩ := p3.pop (rawPin := pinned303a p3.wide) (by decide) 0x303c 2
    (op303a p3.wide).step (op303a p3.wide).writes rfl rfl rfl
  obtain ⟨t1,p1⟩ := p2.pop (rawPin := pinned303c p2.wide) (by decide) 0x303e 2
    (op303c p2.wide).step (op303c p2.wide).writes rfl rfl rfl
  obtain ⟨t0,p0⟩ := p1.pop (rawPin := pinned303e p1.wide) (by decide) 0x303f 1
    (op303e p1.wide).step (op303e p1.wide).writes rfl rfl rfl
  exact p0.leaveBoth rfl rfl

theorem step2f67 [StackModel σ] (h : Binary.Site code s 0x2f67)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2f68 (gpr s 0) :=
  certPushReg (pin := pinned2f67 h.wide) h w 0x2f68 0 1 (op2f67 h.wide).step (op2f67 h.wide).writes rfl rfl rfl

omit [DataModel σ] in
theorem step2f68 (h : PrivateCursor code a s 0x2f68) :
    ∃ t, PrivateCursor code a t 0x2f6b ∧ gpr t = setReg (gpr s) 15 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f68 h.wide) h 0x2f6b (op2f68 h.wide).step (op2f68 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f6b (h : PrivateCursor code a s 0x2f6b) :
    ∃ t, PrivateCursor code a t 0x2f6e ∧ gpr t = setReg (gpr s) 14 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f6b h.wide) h 0x2f6e (op2f6b h.wide).step (op2f6b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f6e (h : PrivateCursor code a s 0x2f6e) :
    ∃ t, PrivateCursor code a t 0x2f71 ∧ gpr t = setReg (gpr s) 3 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f6e h.wide) h 0x2f71 (op2f6e h.wide).step (op2f6e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f71 (h : PrivateCursor code a s 0x2f71) :
    ∃ t, PrivateCursor code a t 0x2f78 ∧ gpr t = setReg (gpr s) 6 (0x1000275be) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f71 h.wide) h 0x2f78 (op2f71 h.wide).step (op2f71 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f78 (h : PrivateCursor code a s 0x2f78) :
    ∃ t, PrivateCursor code a t 0x2f7d ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f78 h.wide) h 0x2f7d (op2f78 h.wide).step (op2f78 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2f7d [StackModel σ] (h : Binary.Site code s 0x2f7d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a1a (pcAt 0x2f82) :=
  certDirect h w 0x2a1a 0x2f82 0xfffffa98 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2f82 (h : PrivateCursor code a s 0x2f82) :
    ∃ t, PrivateCursor code a t 0x2f84 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f82 h.wide) h 0x2f84 (op2f82 h.wide).step (op2f82 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2f84 (h : PrivateCursor code a s 0x2f84) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x302f else 0x2f8a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f84 h.wide) h (if cond s 4 then 0x302f else 0x2f8a)
    (op2f84 h.wide).step (op2f84 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x302f else pcAt 0x2f8a) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2f8a (h : PrivateCursor code a s 0x2f8a) :
    ∃ t, PrivateCursor code a t 0x2f8d ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 15 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f8a h.wide) h 0x2f8d (op2f8a h.wide).step (op2f8a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 15 &&& dword s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2f8d (h : PrivateCursor code a s 0x2f8d) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x3019 else 0x2f93) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f8d h.wide) h (if cond s 4 then 0x3019 else 0x2f93)
    (op2f8d h.wide).step (op2f8d h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x3019 else pcAt 0x2f93) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2f93 (h : PrivateCursor code a s 0x2f93) :
    ∃ t, PrivateCursor code a t 0x2f96 ∧ gpr t = setReg (gpr s) 12 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f93 h.wide) h 0x2f96 (op2f93 h.wide).step (op2f93 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f96 (h : PrivateCursor code a s 0x2f96) :
    ∃ t, PrivateCursor code a t 0x2f99 ∧ gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f96 h.wide) h 0x2f99 (op2f96 h.wide).step (op2f96 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f99 (h : PrivateCursor code a s 0x2f99) :
    ∃ t, PrivateCursor code a t 0x2fa0 ∧ gpr t = setReg (gpr s) 13 (0x1000291d0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2f99 h.wide) h 0x2fa0 (op2f99 h.wide).step (op2f99 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem step2fa0 (h : PrivateCursor code a s 0x2fa0)
    (rd : DataReadable s (gpr s 14 + (gpr s 15 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2fa5 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 14 + (gpr s 15 <<< (0 : Nat)) + 0x0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fa0 h.wide) h 0x2fa5 (op2fa0 h.wide).step (op2fa0 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step2fa5 (h : Binary.Site code s 0x2fa5) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd7) 1) :
    ∃ t, CertPut s t 0x2fa8 (gpr s 5 + 0xffffffffffffffd7) (octet s 0) := by
  refine certPutBlock (pin := pinned2fa5 h.wide) (n := 8) h 0x2fa8 w (octet s 0)
    (op2fa5 h.wide).step (op2fa5 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2fa5,ToolsArgs.certifyAt,movM8R8Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2fa5,ToolsArgs.certifyAt,movM8R8Effect]) rfl

omit [DataModel σ] in
theorem step2fa8 (h : PrivateCursor code a s 0x2fa8) :
    ∃ t, PrivateCursor code a t 0x2fac ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((gpr s 0).toNat ≤ 0x1f) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fa8 h.wide) h 0x2fac (op2fa8 h.wide).step (op2fa8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0x1f) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem step2fac (h : PrivateCursor code a s 0x2fac) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x2fd9 else 0x2fae) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fac h.wide) h (if cond s 7 then 0x2fd9 else 0x2fae)
    (op2fac h.wide).step (op2fac h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2fd9 else pcAt 0x2fae) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2fae (h : Binary.Site code s 0x2fae) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd1) 4) :
    ∃ t, CertPut s t 0x2fb5 (gpr s 5 + 0xffffffffffffffd1) (0x3030755c#32) := by
  refine certPutBlock (pin := pinned2fae h.wide) (n := 32) h 0x2fb5 w (0x3030755c#32)
    (op2fae h.wide).step (op2fae h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2fae,ToolsArgs.certifyAt,movM32Imm32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2fae,ToolsArgs.certifyAt,movM32Imm32Effect]) rfl

omit [DataModel σ] in
theorem step2fb5 (h : PrivateCursor code a s 0x2fb5) :
    ∃ t, PrivateCursor code a t 0x2fb7 ∧ gpr t = setReg (gpr s) 1 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fb5 h.wide) h 0x2fb7 (op2fb5 h.wide).step (op2fb5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2fb7 (h : PrivateCursor code a s 0x2fb7) :
    ∃ t, PrivateCursor code a t 0x2fba ∧ gpr t = setReg (gpr s) 1 ((dword s 1 >>> (0x4 : Nat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fb7 h.wide) h 0x2fba (op2fb7 h.wide).step (op2fb7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem step2fba (h : PrivateCursor code a s 0x2fba)
    (rd : DataReadable s (gpr s 1 + (gpr s 13 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2fbe ∧ gpr t = setReg (gpr s) 1 (mergeGPR 8 (memLoad s.external (gpr s 1 + (gpr s 13 <<< (0 : Nat)) + 0x0) 8) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fba h.wide) h 0x2fbe (op2fba h.wide).step (op2fba h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2fbe (h : Binary.Site code s 0x2fbe) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd5) 1) :
    ∃ t, CertPut s t 0x2fc1 (gpr s 5 + 0xffffffffffffffd5) (octet s 1) := by
  refine certPutBlock (pin := pinned2fbe h.wide) (n := 8) h 0x2fc1 w (octet s 1)
    (op2fbe h.wide).step (op2fbe h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2fbe,ToolsArgs.certifyAt,movM8R8Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2fbe,ToolsArgs.certifyAt,movM8R8Effect]) rfl

omit [DataModel σ] in
theorem step2fc1 (h : PrivateCursor code a s 0x2fc1) :
    ∃ t, PrivateCursor code a t 0x2fc4 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 &&& 0xf).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fc1 h.wide) h 0x2fc4 (op2fc1 h.wide).step (op2fc1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem step2fc4 (h : PrivateCursor code a s 0x2fc4)
    (rd : DataReadable s (gpr s 0 + (gpr s 13 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2fc8 ∧ gpr t = setReg (gpr s) 0 (mergeGPR 8 (memLoad s.external (gpr s 0 + (gpr s 13 <<< (0 : Nat)) + 0x0) 8) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fc4 h.wide) h 0x2fc8 (op2fc4 h.wide).step (op2fc4 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step2fc8 (h : Binary.Site code s 0x2fc8) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd6) 1) :
    ∃ t, CertPut s t 0x2fcb (gpr s 5 + 0xffffffffffffffd6) (octet s 0) := by
  refine certPutBlock (pin := pinned2fc8 h.wide) (n := 8) h 0x2fcb w (octet s 0)
    (op2fc8 h.wide).step (op2fc8 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2fc8,ToolsArgs.certifyAt,movM8R8Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2fc8,ToolsArgs.certifyAt,movM8R8Effect]) rfl

omit [DataModel σ] in
theorem step2fcb (h : PrivateCursor code a s 0x2fcb) :
    ∃ t, PrivateCursor code a t 0x2fce ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fcb h.wide) h 0x2fce (op2fcb h.wide).step (op2fcb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2fce (h : PrivateCursor code a s 0x2fce) :
    ∃ t, PrivateCursor code a t 0x2fd2 ∧ gpr t = setReg (gpr s) 6 ((gpr s 5 + 0xffffffffffffffd1)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fce h.wide) h 0x2fd2 (op2fce h.wide).step (op2fce h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2fd2 (h : PrivateCursor code a s 0x2fd2) :
    ∃ t, PrivateCursor code a t 0x2fd7 ∧ gpr t = setReg (gpr s) 2 (0x6) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fd2 h.wide) h 0x2fd7 (op2fd2 h.wide).step (op2fd2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2fd7 [StackModel σ] (h : PrivateCursor code a s 0x2fd7) :
    ∃ t, PrivateCursor code a t 0x3008 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fd7 h.wide) h 0x3008 (op2fd7 h.wide).step (op2fd7 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2fd9 (h : PrivateCursor code a s 0x2fd9) :
    ∃ t, PrivateCursor code a t 0x2fdd ∧
      gpr t = gpr s ∧ cond t 4 = (gpr s 0 == 0x5c) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fd9 h.wide) h 0x2fdd (op2fd9 h.wide).step (op2fd9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0x5c) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step2fdd (h : PrivateCursor code a s 0x2fdd) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2fe4 else 0x2fdf) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fdd h.wide) h (if cond s 4 then 0x2fe4 else 0x2fdf)
    (op2fdd h.wide).step (op2fdd h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2fe4 else pcAt 0x2fdf) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2fdf (h : PrivateCursor code a s 0x2fdf) :
    ∃ t, PrivateCursor code a t 0x2fe2 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0x22) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fdf h.wide) h 0x2fe2 (op2fdf h.wide).step (op2fdf h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (0x22) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step2fe2 (h : PrivateCursor code a s 0x2fe2) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2ffc else 0x2fe4) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fe2 h.wide) h (if cond s 5 then 0x2ffc else 0x2fe4)
    (op2fe2 h.wide).step (op2fe2 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2ffc else pcAt 0x2fe4) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2fe4 (h : PrivateCursor code a s 0x2fe4) :
    ∃ t, PrivateCursor code a t 0x2fe7 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fe4 h.wide) h 0x2fe7 (op2fe4 h.wide).step (op2fe4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2fe7 (h : PrivateCursor code a s 0x2fe7) :
    ∃ t, PrivateCursor code a t 0x2fee ∧ gpr t = setReg (gpr s) 6 (0x100027210) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fe7 h.wide) h 0x2fee (op2fe7 h.wide).step (op2fe7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2fee (h : PrivateCursor code a s 0x2fee) :
    ∃ t, PrivateCursor code a t 0x2ff3 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fee h.wide) h 0x2ff3 (op2fee h.wide).step (op2fee h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2ff3 [StackModel σ] (h : Binary.Site code s 0x2ff3)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a1a (pcAt 0x2ff8) :=
  certDirect h w 0x2a1a 0x2ff8 0xfffffa22 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2ff8 (h : PrivateCursor code a s 0x2ff8) :
    ∃ t, PrivateCursor code a t 0x2ffa ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ff8 h.wide) h 0x2ffa (op2ff8 h.wide).step (op2ff8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2ffa (h : PrivateCursor code a s 0x2ffa) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x302f else 0x2ffc) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ffa h.wide) h (if cond s 4 then 0x302f else 0x2ffc)
    (op2ffa h.wide).step (op2ffa h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x302f else pcAt 0x2ffc) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2ffc (h : PrivateCursor code a s 0x2ffc) :
    ∃ t, PrivateCursor code a t 0x2fff ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ffc h.wide) h 0x2fff (op2ffc h.wide).step (op2ffc h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2fff (h : PrivateCursor code a s 0x2fff) :
    ∃ t, PrivateCursor code a t 0x3003 ∧ gpr t = setReg (gpr s) 6 ((gpr s 5 + 0xffffffffffffffd7)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2fff h.wide) h 0x3003 (op2fff h.wide).step (op2fff h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step3003 (h : PrivateCursor code a s 0x3003) :
    ∃ t, PrivateCursor code a t 0x3008 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned3003 h.wide) h 0x3008 (op3003 h.wide).step (op3003 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step3008 [StackModel σ] (h : Binary.Site code s 0x3008)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a1a (pcAt 0x300d) :=
  certDirect h w 0x2a1a 0x300d 0xfffffa0d rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step300d (h : PrivateCursor code a s 0x300d) :
    ∃ t, PrivateCursor code a t 0x300f ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned300d h.wide) h 0x300f (op300d h.wide).step (op300d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step300f (h : PrivateCursor code a s 0x300f) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x302f else 0x3011) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned300f h.wide) h (if cond s 4 then 0x302f else 0x3011)
    (op300f h.wide).step (op300f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x302f else pcAt 0x3011) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step3011 (h : PrivateCursor code a s 0x3011) :
    ∃ t, PrivateCursor code a t 0x3014 ∧ gpr t = setReg (gpr s) 15 (gpr s 15 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned3011 h.wide) h 0x3014 (op3011 h.wide).step (op3011 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step3014 (h : PrivateCursor code a s 0x3014) :
    ∃ t, PrivateCursor code a t 0x3017 ∧
      gpr t = gpr s ∧ cond t 5 = !(gpr s 12 == gpr s 15) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned3014 h.wide) h 0x3017 (op3014 h.wide).step (op3014 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 12) (gpr s 15) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step3017 (h : PrivateCursor code a s 0x3017) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2fa0 else 0x3019) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned3017 h.wide) h (if cond s 5 then 0x2fa0 else 0x3019)
    (op3017 h.wide).step (op3017 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2fa0 else pcAt 0x3019) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step3019 (h : PrivateCursor code a s 0x3019) :
    ∃ t, PrivateCursor code a t 0x3020 ∧ gpr t = setReg (gpr s) 6 (0x1000275be) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned3019 h.wide) h 0x3020 (op3019 h.wide).step (op3019 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step3020 (h : PrivateCursor code a s 0x3020) :
    ∃ t, PrivateCursor code a t 0x3023 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned3020 h.wide) h 0x3023 (op3020 h.wide).step (op3020 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step3023 (h : PrivateCursor code a s 0x3023) :
    ∃ t, PrivateCursor code a t 0x3028 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned3023 h.wide) h 0x3028 (op3023 h.wide).step (op3023 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step3028 [StackModel σ] (h : Binary.Site code s 0x3028)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a1a (pcAt 0x302d) :=
  certDirect h w 0x2a1a 0x302d 0xfffff9ed rfl rfl rfl rfl (by decide)

theorem step302d [StackModel σ] (h : PrivateCursor code a s 0x302d) :
    ∃ t, PrivateCursor code a t 0x3031 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned302d h.wide) h 0x3031 (op302d h.wide).step (op302d h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step302f (h : PrivateCursor code a s 0x302f) :
    ∃ t, PrivateCursor code a t 0x3031 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned302f h.wide) h 0x3031 (op302f h.wide).step (op302f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step3031 (h : PrivateCursor code a s 0x3031) :
    ∃ t, PrivateCursor code a t 0x3035 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 + 0x8) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned3031 h.wide) h 0x3035 (op3031 h.wide).step (op3031 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 4) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote.Protected
