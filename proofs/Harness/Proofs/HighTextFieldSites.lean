import Harness.Proofs.HighTextProtectedFrame
import Harness.Proofs.HighTextSpec
import Harness.Proofs.ProcessHighDeliverOps

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Transport (CertWalk ProtectedWalk SafeReturn)

open Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

omit [DataModel σ] in
theorem step2a5c (h : PrivateCursor code a s 0x2a5c) :
    ∃ t, PrivateCursor code a t 0x2a5f ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a5c h.wide) h 0x2a5f (op2a5c h.wide).step (op2a5c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 5) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem saveFrame [StackModel σ] [Separate σ] (h : Binary.Site code s 0x2a5b) (st : Start s) :
    ∃ t, ProtectedSaving code s t 0x2a68 true 6 ∧ gpr t 5 = slotSP s 1 := by
  have p0 := protectedBeginSave (full := true) h st
  obtain ⟨t1,p1,_⟩ := p0.push (rawPin := pinned2a5b h.wide) found (by decide) rfl 0x2a5c 1
    (op2a5b h.wide).step (op2a5b h.wide).writes rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := step2a5c (PrivateCursor.start p1.toSite)
  have top := p1.sp
  have p1 := p1.bp pb gb
  obtain ⟨t2,p2,bp2⟩ := p1.push (rawPin := pinned2a5f h.wide) found (by decide) (p1.keep _ (by decide) (by decide)) 0x2a61 2
    (op2a5f h.wide).step (op2a5f h.wide).writes rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := p2.push (rawPin := pinned2a61 h.wide) found (by decide) (p2.keep _ (by decide) (by decide)) 0x2a63 2
    (op2a61 h.wide).step (op2a61 h.wide).writes rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := p3.push (rawPin := pinned2a63 h.wide) found (by decide) (p3.keep _ (by decide) (by decide)) 0x2a65 2
    (op2a63 h.wide).step (op2a63 h.wide).writes rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := p4.push (rawPin := pinned2a65 h.wide) found (by decide) (p4.keep _ (by decide) (by decide)) 0x2a67 2
    (op2a65 h.wide).step (op2a65 h.wide).writes rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := p5.push (rawPin := pinned2a67 h.wide) found (by decide) (p5.keep _ (by decide) (by decide)) 0x2a68 1
    (op2a67 h.wide).step (op2a67 h.wide).writes rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact top

theorem restoreFrame [StackModel σ] {rax rdx : Word}
    (p6 : ProtectedExit code s t 0x2bbc true 6 m rax rdx) :
    ∃ u, Back s u rax rdx ∧ u.external = m ∧ CertWalk s u ∧
      (PrivatePC (stackTop s) → ProtectedWalk s u) := by
  obtain ⟨t5,p5⟩ := p6.pop (rawPin := pinned2bbc p6.wide) (by decide) 0x2bbd 1
    (op2bbc p6.wide).step (op2bbc p6.wide).writes rfl rfl rfl
  obtain ⟨t4,p4⟩ := p5.pop (rawPin := pinned2bbd p5.wide) (by decide) 0x2bbf 2
    (op2bbd p5.wide).step (op2bbd p5.wide).writes rfl rfl rfl
  obtain ⟨t3,p3⟩ := p4.pop (rawPin := pinned2bbf p4.wide) (by decide) 0x2bc1 2
    (op2bbf p4.wide).step (op2bbf p4.wide).writes rfl rfl rfl
  obtain ⟨t2,p2⟩ := p3.pop (rawPin := pinned2bc1 p3.wide) (by decide) 0x2bc3 2
    (op2bc1 p3.wide).step (op2bc1 p3.wide).writes rfl rfl rfl
  obtain ⟨t1,p1⟩ := p2.pop (rawPin := pinned2bc3 p2.wide) (by decide) 0x2bc5 2
    (op2bc3 p2.wide).step (op2bc3 p2.wide).writes rfl rfl rfl
  obtain ⟨t0,p0⟩ := p1.pop (rawPin := pinned2bc5 p1.wide) (by decide) 0x2bc6 1
    (op2bc5 p1.wide).step (op2bc5 p1.wide).writes rfl rfl rfl
  exact p0.leaveBoth rfl rfl

theorem step2a68 [StackModel σ] (h : Binary.Site code s 0x2a68)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a69 (gpr s 0) :=
  certPushReg (pin := pinned2a68 h.wide) h w 0x2a69 0 1 (op2a68 h.wide).step (op2a68 h.wide).writes rfl rfl rfl

omit [DataModel σ] in
theorem step2a69 (h : PrivateCursor code a s 0x2a69) :
    ∃ t, PrivateCursor code a t 0x2a6b ∧ gpr t = setReg (gpr s) 3 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a69 h.wide) h 0x2a6b (op2a69 h.wide).step (op2a69 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a6b (h : PrivateCursor code a s 0x2a6b) :
    ∃ t, PrivateCursor code a t 0x2a6e ∧ gpr t = setReg (gpr s) 15 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a6b h.wide) h 0x2a6e (op2a6b h.wide).step (op2a6b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a6e (h : PrivateCursor code a s 0x2a6e) :
    ∃ t, PrivateCursor code a t 0x2a71 ∧ gpr t = setReg (gpr s) 12 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a6e h.wide) h 0x2a71 (op2a6e h.wide).step (op2a6e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a71 (h : PrivateCursor code a s 0x2a71) :
    ∃ t, PrivateCursor code a t 0x2a78 ∧ gpr t = setReg (gpr s) 6 (0x1000275be) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a71 h.wide) h 0x2a78 (op2a71 h.wide).step (op2a71 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a78 (h : PrivateCursor code a s 0x2a78) :
    ∃ t, PrivateCursor code a t 0x2a7d ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a78 h.wide) h 0x2a7d (op2a78 h.wide).step (op2a78 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2a7d [StackModel σ] (h : Binary.Site code s 0x2a7d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a1a (pcAt 0x2a82) :=
  certDirect h w 0x2a1a 0x2a82 0xffffff98 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2a82 (h : PrivateCursor code a s 0x2a82) :
    ∃ t, PrivateCursor code a t 0x2a85 ∧ gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a82 h.wide) h 0x2a85 (op2a82 h.wide).step (op2a82 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a85 (h : PrivateCursor code a s 0x2a85) :
    ∃ t, PrivateCursor code a t 0x2a87 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a85 h.wide) h 0x2a87 (op2a85 h.wide).step (op2a85 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2a87 (h : PrivateCursor code a s 0x2a87) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2bb5 else 0x2a8d) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a87 h.wide) h (if cond s 4 then 0x2bb5 else 0x2a8d)
    (op2a87 h.wide).step (op2a87 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2bb5 else pcAt 0x2a8d) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2a8d (h : PrivateCursor code a s 0x2a8d)
    (rd : DataReadable s (gpr s 12 + 0x8) 4) :
    ∃ t, PrivateCursor code a t 0x2a92 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 12 + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a8d h.wide) h 0x2a92 (op2a8d h.wide).step (op2a8d h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a92 (h : PrivateCursor code a s 0x2a92) :
    ∃ t, PrivateCursor code a t 0x2a94 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a92 h.wide) h 0x2a94 (op2a92 h.wide).step (op2a92 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2a94 (h : PrivateCursor code a s 0x2a94) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2bb5 else 0x2a9a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a94 h.wide) h (if cond s 4 then 0x2bb5 else 0x2a9a)
    (op2a94 h.wide).step (op2a94 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2bb5 else pcAt 0x2a9a) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2a9a (h : PrivateCursor code a s 0x2a9a) :
    ∃ t, PrivateCursor code a t 0x2a9d ∧ gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a9a h.wide) h 0x2a9d (op2a9a h.wide).step (op2a9a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a9d (h : PrivateCursor code a s 0x2a9d) :
    ∃ t, PrivateCursor code a t 0x2aa0 ∧ gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a9d h.wide) h 0x2aa0 (op2a9d h.wide).step (op2a9d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem step2aa0 (h : PrivateCursor code a s 0x2aa0)
    (rd : DataReadable s (gpr s 12 + 0x0) 8) :
    ∃ t, PrivateCursor code a t 0x2aa4 ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 12 + 0x0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2aa0 h.wide) h 0x2aa4 (op2aa0 h.wide).step (op2aa0 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2aa4 (h : PrivateCursor code a s 0x2aa4) :
    ∃ t, PrivateCursor code a t 0x2aa8 ∧ gpr t = setReg (gpr s) 2 ((gpr s 1 + 0x1)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2aa4 h.wide) h 0x2aa8 (op2aa4 h.wide).step (op2aa4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2aa8 (h : Binary.Site code s 0x2aa8) (w : DataWritable s (gpr s 12 + 0x0) 8) :
    ∃ t, CertPut s t 0x2aac (gpr s 12 + 0x0) (gpr s 2) := by
  refine certPutBlock (pin := pinned2aa8 h.wide) (n := 64) h 0x2aac w (gpr s 2)
    (op2aa8 h.wide).step (op2aa8 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2aa8,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2aa8,ToolsArgs.certifyAt]) rfl

theorem step2aac (h : PrivateCursor code a s 0x2aac)
    (rd : DataReadable s (gpr s 1 + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2aae ∧ gpr t = setReg (gpr s) 1 (mergeGPR 8 (memLoad s.external (gpr s 1 + 0x0) 8) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2aac h.wide) h 0x2aae (op2aac h.wide).step (op2aac h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2aae (h : PrivateCursor code a s 0x2aae) :
    ∃ t, PrivateCursor code a t 0x2ab0 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 - 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2aae h.wide) h 0x2ab0 (op2aae h.wide).step (op2aae h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem step2ab0 (h : Binary.Site code s 0x2ab0) (w : DataWritable s (gpr s 12 + 0x8) 4) :
    ∃ t, CertPut s t 0x2ab5 (gpr s 12 + 0x8) (dword s 0) := by
  refine certPutBlock (pin := pinned2ab0 h.wide) (n := 32) h 0x2ab5 w (dword s 0)
    (op2ab0 h.wide).step (op2ab0 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2ab0,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2ab0,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2ab5 (h : PrivateCursor code a s 0x2ab5) :
    ∃ t, PrivateCursor code a t 0x2ab8 ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 1 == 0x22) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ab5 h.wide) h 0x2ab8 (op2ab5 h.wide).step (op2ab5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) (0x22) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step2ab8 (h : PrivateCursor code a s 0x2ab8) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2bab else 0x2abe) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ab8 h.wide) h (if cond s 4 then 0x2bab else 0x2abe)
    (op2ab8 h.wide).step (op2ab8 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2bab else pcAt 0x2abe) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2abe (h : PrivateCursor code a s 0x2abe) :
    ∃ t, PrivateCursor code a t 0x2ac1 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 1).toNat < 0x20) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2abe h.wide) h 0x2ac1 (op2abe h.wide).step (op2abe h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) (0x20) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2ac1 (h : PrivateCursor code a s 0x2ac1) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2bb5 else 0x2ac7) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ac1 h.wide) h (if cond s 2 then 0x2bb5 else 0x2ac7)
    (op2ac1 h.wide).step (op2ac1 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2bb5 else pcAt 0x2ac7) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2ac7 (h : PrivateCursor code a s 0x2ac7) :
    ∃ t, PrivateCursor code a t 0x2aca ∧ gpr t = setReg (gpr s) 13 ((dword s 13 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ac7 h.wide) h 0x2aca (op2ac7 h.wide).step (op2ac7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2aca (h : PrivateCursor code a s 0x2aca) :
    ∃ t, PrivateCursor code a t 0x2acd ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((dword s 13).toNat ≤ (dword s 15).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2aca h.wide) h 0x2acd (op2aca h.wide).step (op2aca h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) (dword s 15) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem step2acd (h : PrivateCursor code a s 0x2acd) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x2bb5 else 0x2ad3) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2acd h.wide) h (if cond s 7 then 0x2bb5 else 0x2ad3)
    (op2acd h.wide).step (op2acd h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2bb5 else pcAt 0x2ad3) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2ad3 (h : PrivateCursor code a s 0x2ad3) :
    ∃ t, PrivateCursor code a t 0x2ad6 ∧
      gpr t = gpr s ∧ cond t 5 = !(octet s 1 == 0x5c) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ad3 h.wide) h 0x2ad6 (op2ad3 h.wide).step (op2ad3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) (0x5c) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step2ad6 (h : PrivateCursor code a s 0x2ad6) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2b08 else 0x2ad8) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ad6 h.wide) h (if cond s 5 then 0x2b08 else 0x2ad8)
    (op2ad6 h.wide).step (op2ad6 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2b08 else pcAt 0x2ad8) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2ad8 (h : PrivateCursor code a s 0x2ad8) :
    ∃ t, PrivateCursor code a t 0x2adb ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ad8 h.wide) h 0x2adb (op2ad8 h.wide).step (op2ad8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2adb (h : PrivateCursor code a s 0x2adb) :
    ∃ t, PrivateCursor code a t 0x2ae2 ∧ gpr t = setReg (gpr s) 6 (0x100027210) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2adb h.wide) h 0x2ae2 (op2adb h.wide).step (op2adb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2ae2 (h : PrivateCursor code a s 0x2ae2) :
    ∃ t, PrivateCursor code a t 0x2ae7 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ae2 h.wide) h 0x2ae7 (op2ae2 h.wide).step (op2ae2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2ae7 [StackModel σ] (h : Binary.Site code s 0x2ae7)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a1a (pcAt 0x2aec) :=
  certDirect h w 0x2a1a 0x2aec 0xffffff2e rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2aec (h : PrivateCursor code a s 0x2aec) :
    ∃ t, PrivateCursor code a t 0x2aee ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2aec h.wide) h 0x2aee (op2aec h.wide).step (op2aec h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem step2aee (h : PrivateCursor code a s 0x2aee) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2b08 else 0x2af0) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2aee h.wide) h (if cond s 5 then 0x2b08 else 0x2af0)
    (op2aee h.wide).step (op2aee h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2b08 else pcAt 0x2af0) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2af0 (h : PrivateCursor code a s 0x2af0) :
    ∃ t, PrivateCursor code a t 0x2af3 ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2af0 h.wide) h 0x2af3 (op2af0 h.wide).step (op2af0 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2af3 (h : PrivateCursor code a s 0x2af3) :
    ∃ t, PrivateCursor code a t 0x2afa ∧ gpr t = setReg (gpr s) 6 (0x1000275be) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2af3 h.wide) h 0x2afa (op2af3 h.wide).step (op2af3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2afa (h : PrivateCursor code a s 0x2afa) :
    ∃ t, PrivateCursor code a t 0x2aff ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2afa h.wide) h 0x2aff (op2afa h.wide).step (op2afa h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2aff [StackModel σ] (h : Binary.Site code s 0x2aff)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a1a (pcAt 0x2b04) :=
  certDirect h w 0x2a1a 0x2b04 0xffffff16 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2b04 (h : PrivateCursor code a s 0x2b04) :
    ∃ t, PrivateCursor code a t 0x2b06 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b04 h.wide) h 0x2b06 (op2b04 h.wide).step (op2b04 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2b06 (h : PrivateCursor code a s 0x2b06) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2b16 else 0x2b08) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b06 h.wide) h (if cond s 4 then 0x2b16 else 0x2b08)
    (op2b06 h.wide).step (op2b06 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2b16 else pcAt 0x2b08) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2b08 (h : PrivateCursor code a s 0x2b08)
    (rd : DataReadable s (gpr s 12 + 0x8) 4) :
    ∃ t, PrivateCursor code a t 0x2b0d ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 12 + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b08 h.wide) h 0x2b0d (op2b08 h.wide).step (op2b08 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b0d (h : PrivateCursor code a s 0x2b0d) :
    ∃ t, PrivateCursor code a t 0x2b0f ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b0d h.wide) h 0x2b0f (op2b0d h.wide).step (op2b0d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem step2b0f (h : PrivateCursor code a s 0x2b0f) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2aa0 else 0x2b11) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b0f h.wide) h (if cond s 5 then 0x2aa0 else 0x2b11)
    (op2b0f h.wide).step (op2b0f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2aa0 else pcAt 0x2b11) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2b11 [StackModel σ] (h : PrivateCursor code a s 0x2b11) :
    ∃ t, PrivateCursor code a t 0x2bb5 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b11 h.wide) h 0x2bb5 (op2b11 h.wide).step (op2b11 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b16 (h : PrivateCursor code a s 0x2b16) :
    ∃ t, PrivateCursor code a t 0x2b19 ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b16 h.wide) h 0x2b19 (op2b16 h.wide).step (op2b16 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b19 (h : PrivateCursor code a s 0x2b19) :
    ∃ t, PrivateCursor code a t 0x2b20 ∧ gpr t = setReg (gpr s) 6 (0x10002722d) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b19 h.wide) h 0x2b20 (op2b19 h.wide).step (op2b19 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b20 (h : PrivateCursor code a s 0x2b20) :
    ∃ t, PrivateCursor code a t 0x2b25 ∧ gpr t = setReg (gpr s) 2 (0x3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b20 h.wide) h 0x2b25 (op2b20 h.wide).step (op2b20 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2b25 [StackModel σ] (h : Binary.Site code s 0x2b25)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a1a (pcAt 0x2b2a) :=
  certDirect h w 0x2a1a 0x2b2a 0xfffffef0 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2b2a (h : PrivateCursor code a s 0x2b2a) :
    ∃ t, PrivateCursor code a t 0x2b2c ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b2a h.wide) h 0x2b2c (op2b2a h.wide).step (op2b2a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2b2c (h : PrivateCursor code a s 0x2b2c) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2bb5 else 0x2b32) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b2c h.wide) h (if cond s 4 then 0x2bb5 else 0x2b32)
    (op2b2c h.wide).step (op2b2c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2bb5 else pcAt 0x2b32) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2b32 (h : PrivateCursor code a s 0x2b32)
    (rd : DataReadable s (gpr s 12 + 0x8) 4) :
    ∃ t, PrivateCursor code a t 0x2b37 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 12 + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b32 h.wide) h 0x2b37 (op2b32 h.wide).step (op2b32 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b37 (h : PrivateCursor code a s 0x2b37) :
    ∃ t, PrivateCursor code a t 0x2b3a ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 0).toNat < 0x2) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b37 h.wide) h 0x2b3a (op2b37 h.wide).step (op2b37 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (0x2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2b3a (h : PrivateCursor code a s 0x2b3a) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2bb5 else 0x2b3c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b3a h.wide) h (if cond s 2 then 0x2bb5 else 0x2b3c)
    (op2b3a h.wide).step (op2b3a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2bb5 else pcAt 0x2b3c) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2b3c (h : PrivateCursor code a s 0x2b3c)
    (rd : DataReadable s (gpr s 12 + 0x0) 8) :
    ∃ t, PrivateCursor code a t 0x2b40 ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 12 + 0x0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b3c h.wide) h 0x2b40 (op2b3c h.wide).step (op2b3c h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2b40 (h : PrivateCursor code a s 0x2b40)
    (rd : DataReadable s (gpr s 1 + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2b43 ∧ gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 1 + 0x0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b40 h.wide) h 0x2b43 (op2b40 h.wide).step (op2b40 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b43 (h : PrivateCursor code a s 0x2b43) :
    ∃ t, PrivateCursor code a t 0x2b46 ∧ gpr t = setReg (gpr s) 6 (((gpr s 2 + 0xffffffffffffffd0).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b43 h.wide) h 0x2b46 (op2b43 h.wide).step (op2b43 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b46 (h : PrivateCursor code a s 0x2b46) :
    ∃ t, PrivateCursor code a t 0x2b4a ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((octet s 6).toNat ≤ 0x9) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b46 h.wide) h 0x2b4a (op2b46 h.wide).step (op2b46 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) (0x9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem step2b4a (h : PrivateCursor code a s 0x2b4a) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x2b51 else 0x2b4c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b4a h.wide) h (if cond s 7 then 0x2b51 else 0x2b4c)
    (op2b4a h.wide).step (op2b4a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2b51 else pcAt 0x2b4c) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b4c (h : PrivateCursor code a s 0x2b4c) :
    ∃ t, PrivateCursor code a t 0x2b4f ∧ gpr t = setReg (gpr s) 2 ((dword s 2 + 0xffffffd0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b4c h.wide) h 0x2b4f (op2b4c h.wide).step (op2b4c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem step2b4f [StackModel σ] (h : PrivateCursor code a s 0x2b4f) :
    ∃ t, PrivateCursor code a t 0x2b64 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b4f h.wide) h 0x2b64 (op2b4f h.wide).step (op2b4f h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b51 (h : PrivateCursor code a s 0x2b51) :
    ∃ t, PrivateCursor code a t 0x2b54 ∧ gpr t = setReg (gpr s) 6 (((gpr s 2 + 0xffffffffffffff9f).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b51 h.wide) h 0x2b54 (op2b51 h.wide).step (op2b51 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b54 (h : PrivateCursor code a s 0x2b54) :
    ∃ t, PrivateCursor code a t 0x2b58 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 6).toNat < 0x6) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b54 h.wide) h 0x2b58 (op2b54 h.wide).step (op2b54 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) (0x6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2b58 (h : PrivateCursor code a s 0x2b58) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2b61 else 0x2b5a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b58 h.wide) h (if cond s 2 then 0x2b61 else 0x2b5a)
    (op2b58 h.wide).step (op2b58 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2b61 else pcAt 0x2b5a) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b5a (h : PrivateCursor code a s 0x2b5a) :
    ∃ t, PrivateCursor code a t 0x2b5f ∧ gpr t = setReg (gpr s) 2 (0xffffffff) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b5a h.wide) h 0x2b5f (op2b5a h.wide).step (op2b5a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2b5f [StackModel σ] (h : PrivateCursor code a s 0x2b5f) :
    ∃ t, PrivateCursor code a t 0x2b64 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b5f h.wide) h 0x2b64 (op2b5f h.wide).step (op2b5f h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b61 (h : PrivateCursor code a s 0x2b61) :
    ∃ t, PrivateCursor code a t 0x2b64 ∧ gpr t = setReg (gpr s) 2 ((dword s 2 + 0xffffffa9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b61 h.wide) h 0x2b64 (op2b61 h.wide).step (op2b61 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem step2b64 (h : PrivateCursor code a s 0x2b64)
    (rd : DataReadable s (gpr s 1 + 0x1) 1) :
    ∃ t, PrivateCursor code a t 0x2b68 ∧ gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 1 + 0x1) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b64 h.wide) h 0x2b68 (op2b64 h.wide).step (op2b64 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b68 (h : PrivateCursor code a s 0x2b68) :
    ∃ t, PrivateCursor code a t 0x2b6b ∧ gpr t = setReg (gpr s) 7 (((gpr s 6 + 0xffffffffffffffd0).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b68 h.wide) h 0x2b6b (op2b68 h.wide).step (op2b68 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b6b (h : PrivateCursor code a s 0x2b6b) :
    ∃ t, PrivateCursor code a t 0x2b6f ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((octet s 7).toNat ≤ 0x9) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b6b h.wide) h 0x2b6f (op2b6b h.wide).step (op2b6b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 7) (0x9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem step2b6f (h : PrivateCursor code a s 0x2b6f) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x2b76 else 0x2b71) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b6f h.wide) h (if cond s 7 then 0x2b76 else 0x2b71)
    (op2b6f h.wide).step (op2b6f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2b76 else pcAt 0x2b71) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b71 (h : PrivateCursor code a s 0x2b71) :
    ∃ t, PrivateCursor code a t 0x2b74 ∧ gpr t = setReg (gpr s) 6 ((dword s 6 + 0xffffffd0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b71 h.wide) h 0x2b74 (op2b71 h.wide).step (op2b71 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem step2b74 [StackModel σ] (h : PrivateCursor code a s 0x2b74) :
    ∃ t, PrivateCursor code a t 0x2b89 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b74 h.wide) h 0x2b89 (op2b74 h.wide).step (op2b74 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b76 (h : PrivateCursor code a s 0x2b76) :
    ∃ t, PrivateCursor code a t 0x2b79 ∧ gpr t = setReg (gpr s) 7 (((gpr s 6 + 0xffffffffffffff9f).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b76 h.wide) h 0x2b79 (op2b76 h.wide).step (op2b76 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b79 (h : PrivateCursor code a s 0x2b79) :
    ∃ t, PrivateCursor code a t 0x2b7d ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 7).toNat < 0x6) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b79 h.wide) h 0x2b7d (op2b79 h.wide).step (op2b79 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 7) (0x6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2b7d (h : PrivateCursor code a s 0x2b7d) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2b86 else 0x2b7f) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b7d h.wide) h (if cond s 2 then 0x2b86 else 0x2b7f)
    (op2b7d h.wide).step (op2b7d h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2b86 else pcAt 0x2b7f) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b7f (h : PrivateCursor code a s 0x2b7f) :
    ∃ t, PrivateCursor code a t 0x2b84 ∧ gpr t = setReg (gpr s) 6 (0xffffffff) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b7f h.wide) h 0x2b84 (op2b7f h.wide).step (op2b7f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step2b84 [StackModel σ] (h : PrivateCursor code a s 0x2b84) :
    ∃ t, PrivateCursor code a t 0x2b89 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b84 h.wide) h 0x2b89 (op2b84 h.wide).step (op2b84 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b86 (h : PrivateCursor code a s 0x2b86) :
    ∃ t, PrivateCursor code a t 0x2b89 ∧ gpr t = setReg (gpr s) 6 ((dword s 6 + 0xffffffa9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b86 h.wide) h 0x2b89 (op2b86 h.wide).step (op2b86 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2b89 (h : PrivateCursor code a s 0x2b89) :
    ∃ t, PrivateCursor code a t 0x2b8c ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((dword s 2).toNat ≤ 0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b89 h.wide) h 0x2b8c (op2b89 h.wide).step (op2b89 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (0x1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem step2b8c (h : PrivateCursor code a s 0x2b8c) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x2bb5 else 0x2b8e) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b8c h.wide) h (if cond s 7 then 0x2bb5 else 0x2b8e)
    (op2b8c h.wide).step (op2b8c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2bb5 else pcAt 0x2b8e) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b8e (h : PrivateCursor code a s 0x2b8e) :
    ∃ t, PrivateCursor code a t 0x2b90 ∧
      gpr t = gpr s ∧ cond t 8 = (dword s 6).msb := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b8e h.wide) h 0x2b90 (op2b8e h.wide).step (op2b8e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).SF = (dword s 6 &&& dword s 6).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,f,BitVec.and_self]

theorem step2b90 (h : PrivateCursor code a s 0x2b90) :
    ∃ t, PrivateCursor code a t (if cond s 8 then 0x2bb5 else 0x2b92) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b90 h.wide) h (if cond s 8 then 0x2bb5 else 0x2b92)
    (op2b90 h.wide).step (op2b90 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 8 then pcAt 0x2bb5 else pcAt 0x2b92) = _; cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b92 (h : PrivateCursor code a s 0x2b92) :
    ∃ t, PrivateCursor code a t 0x2b94 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ||| dword s 2).setWidth 64) ∧ cond t 4 = ((dword s 6 ||| dword s 2) == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b92 h.wide) h 0x2b94 (op2b92 h.wide).step (op2b92 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 6 ||| dword s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f]

theorem step2b94 (h : PrivateCursor code a s 0x2b94) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2bb5 else 0x2b96) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b94 h.wide) h (if cond s 4 then 0x2bb5 else 0x2b96)
    (op2b94 h.wide).step (op2b94 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2bb5 else pcAt 0x2b96) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2b96 (h : PrivateCursor code a s 0x2b96) :
    ∃ t, PrivateCursor code a t 0x2b9a ∧ gpr t = setReg (gpr s) 1 (gpr s 1 + 0x2) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b96 h.wide) h 0x2b9a (op2b96 h.wide).step (op2b96 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem step2b9a (h : Binary.Site code s 0x2b9a) (w : DataWritable s (gpr s 12 + 0x0) 8) :
    ∃ t, CertPut s t 0x2b9e (gpr s 12 + 0x0) (gpr s 1) := by
  refine certPutBlock (pin := pinned2b9a h.wide) (n := 64) h 0x2b9e w (gpr s 1)
    (op2b9a h.wide).step (op2b9a h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2b9a,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2b9a,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2b9e (h : PrivateCursor code a s 0x2b9e) :
    ∃ t, PrivateCursor code a t 0x2ba1 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 + 0xfffffffe).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2b9e h.wide) h 0x2ba1 (op2b9e h.wide).step (op2b9e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem step2ba1 (h : Binary.Site code s 0x2ba1) (w : DataWritable s (gpr s 12 + 0x8) 4) :
    ∃ t, CertPut s t 0x2ba6 (gpr s 12 + 0x8) (dword s 0) := by
  refine certPutBlock (pin := pinned2ba1 h.wide) (n := 32) h 0x2ba6 w (dword s 0)
    (op2ba1 h.wide).step (op2ba1 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2ba1,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2ba1,ToolsArgs.certifyAt]) rfl

theorem step2ba6 [StackModel σ] (h : PrivateCursor code a s 0x2ba6) :
    ∃ t, PrivateCursor code a t 0x2b0d ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ba6 h.wide) h 0x2b0d (op2ba6 h.wide).step (op2ba6 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2bab (h : PrivateCursor code a s 0x2bab) :
    ∃ t, PrivateCursor code a t 0x2bae ∧ gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bab h.wide) h 0x2bae (op2bab h.wide).step (op2bab h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2bae (h : PrivateCursor code a s 0x2bae) :
    ∃ t, PrivateCursor code a t 0x2bb1 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ||| dword s 3).setWidth 64) ∧ cond t 5 = !((dword s 13 ||| dword s 3) == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bae h.wide) h 0x2bb1 (op2bae h.wide).step (op2bae h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 13) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 13 ||| dword s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f]

omit [DataModel σ] in
theorem step2bb1 (h : PrivateCursor code a s 0x2bb1) :
    ∃ t, PrivateCursor code a t 0x2bb5 ∧ gpr t = setReg (gpr s) 14 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 14)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bb1 h.wide) h 0x2bb5 (op2bb1 h.wide).step (op2bb1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2bb5 (h : PrivateCursor code a s 0x2bb5) :
    ∃ t, PrivateCursor code a t 0x2bb8 ∧ gpr t = setReg (gpr s) 0 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bb5 h.wide) h 0x2bb8 (op2bb5 h.wide).step (op2bb5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2bb8 (h : PrivateCursor code a s 0x2bb8) :
    ∃ t, PrivateCursor code a t 0x2bbc ∧ gpr t = setReg (gpr s) 4 (gpr s 4 + 0x8) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bb8 h.wide) h 0x2bbc (op2bb8 h.wide).step (op2bb8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 4) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field.Checked
