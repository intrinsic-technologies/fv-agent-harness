import Harness.Proofs.ProcessHighDeliverOps
import Harness.Proofs.HighTextProtectedFrame
import Harness.Proofs.ServiceHistoryDeliverySites

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open ServiceElf.Transport (ProtectedWalk)
open Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

omit [DataModel σ] in
theorem step2bc8 (h : PrivateCursor code a s 0x2bc8) :
    ∃ t, PrivateCursor code a t 0x2bcb ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bc8 h.wide) h 0x2bcb (op2bc8 h.wide).step (op2bc8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 5) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem saveFrame [StackModel σ] [Separate σ] (h : Binary.Site code s 0x2bc7) (st : Start s) :
    ∃ t, ProtectedSaving code s t 0x2bd4 true 6 ∧ gpr t 5 = slotSP s 1 := by
  have p0 := protectedBeginSave (full := true) h st
  obtain ⟨t1,p1,_⟩ := p0.push (rawPin := pinned2bc7 h.wide) found (by decide) rfl 0x2bc8 1
    (op2bc7 h.wide).step (op2bc7 h.wide).writes rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := step2bc8 (PrivateCursor.start p1.toSite)
  have top := p1.sp
  have p1 := p1.bp pb gb
  obtain ⟨t2,p2,bp2⟩ := p1.push (rawPin := pinned2bcb h.wide) found (by decide) (p1.keep _ (by decide) (by decide)) 0x2bcd 2
    (op2bcb h.wide).step (op2bcb h.wide).writes rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := p2.push (rawPin := pinned2bcd h.wide) found (by decide) (p2.keep _ (by decide) (by decide)) 0x2bcf 2
    (op2bcd h.wide).step (op2bcd h.wide).writes rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := p3.push (rawPin := pinned2bcf h.wide) found (by decide) (p3.keep _ (by decide) (by decide)) 0x2bd1 2
    (op2bcf h.wide).step (op2bcf h.wide).writes rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := p4.push (rawPin := pinned2bd1 h.wide) found (by decide) (p4.keep _ (by decide) (by decide)) 0x2bd3 2
    (op2bd1 h.wide).step (op2bd1 h.wide).writes rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := p5.push (rawPin := pinned2bd3 h.wide) found (by decide) (p5.keep _ (by decide) (by decide)) 0x2bd4 1
    (op2bd3 h.wide).step (op2bd3 h.wide).writes rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact top

theorem restoreFrame [StackModel σ] {rax rdx : Word}
    (p6 : ProtectedExit code s t 0x2f27 true 6 m rax rdx) (away : PrivatePC (stackTop s)) :
    ∃ u, Back s u rax rdx ∧ u.external = m ∧ ProtectedWalk s u := by
  obtain ⟨t5,p5⟩ := p6.pop (rawPin := pinned2f27 p6.wide) (by decide) 0x2f28 1
    (op2f27 p6.wide).step (op2f27 p6.wide).writes rfl rfl rfl
  obtain ⟨t4,p4⟩ := p5.pop (rawPin := pinned2f28 p5.wide) (by decide) 0x2f2a 2
    (op2f28 p5.wide).step (op2f28 p5.wide).writes rfl rfl rfl
  obtain ⟨t3,p3⟩ := p4.pop (rawPin := pinned2f2a p4.wide) (by decide) 0x2f2c 2
    (op2f2a p4.wide).step (op2f2a p4.wide).writes rfl rfl rfl
  obtain ⟨t2,p2⟩ := p3.pop (rawPin := pinned2f2c p3.wide) (by decide) 0x2f2e 2
    (op2f2c p3.wide).step (op2f2c p3.wide).writes rfl rfl rfl
  obtain ⟨t1,p1⟩ := p2.pop (rawPin := pinned2f2e p2.wide) (by decide) 0x2f30 2
    (op2f2e p2.wide).step (op2f2e p2.wide).writes rfl rfl rfl
  obtain ⟨t0,p0⟩ := p1.pop (rawPin := pinned2f30 p1.wide) (by decide) 0x2f31 1
    (op2f30 p1.wide).step (op2f30 p1.wide).writes rfl rfl rfl
  exact p0.leave rfl rfl away

omit [DataModel σ] in
theorem step2bd4 (h : PrivateCursor code a s 0x2bd4) :
    ∃ t, PrivateCursor code a t 0x2bd8 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 - 0x38) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bd4 h.wide) h 0x2bd8 (op2bd4 h.wide).step (op2bd4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 4) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2bd8 (h : PrivateCursor code a s 0x2bd8) :
    ∃ t, PrivateCursor code a t 0x2bda ∧ gpr t = setReg (gpr s) 3 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bd8 h.wide) h 0x2bda (op2bd8 h.wide).step (op2bd8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem step2bda (h : Binary.Site code s 0x2bda) (w : DataWritable s (gpr s 5 + 0xffffffffffffffb8) 8) :
    ∃ t, CertPut s t 0x2bde (gpr s 5 + 0xffffffffffffffb8) (gpr s 7) := by
  refine certPutBlock (pin := pinned2bda h.wide) (n := 64) h 0x2bde w (gpr s 7)
    (op2bda h.wide).step (op2bda h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2bda,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2bda,ToolsArgs.certifyAt]) rfl

theorem step2bde (h : PrivateCursor code a s 0x2bde)
    (rd : DataReadable s 0x100166694 4) :
    ∃ t, PrivateCursor code a t 0x2be4 ∧ gpr t = setReg (gpr s) 1 ((memLoad s.external 0x100166694 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bde h.wide) h 0x2be4 (op2bde h.wide).step (op2bde h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2be4 (h : Binary.Site code s 0x2be4) (w : DataWritable s 0x100166694 4) :
    ∃ t, CertPut s t 0x2bee 0x100166694 (0x4#32) := by
  refine certPutBlock (pin := pinned2be4 h.wide) (n := 32) h 0x2bee w (0x4#32)
    (op2be4 h.wide).step (op2be4 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2be4,ToolsArgs.certifyAt,movM32Imm32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2be4,ToolsArgs.certifyAt,movM32Imm32Effect]) rfl

omit [DataModel σ] in
theorem step2bee (h : PrivateCursor code a s 0x2bee) :
    ∃ t, PrivateCursor code a t 0x2bf4 ∧ gpr t = setReg (gpr s) 6 (((gpr s 3 + 0xffffffffffbfffff).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bee h.wide) h 0x2bf4 (op2bee h.wide).step (op2bee h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2bf4 (h : PrivateCursor code a s 0x2bf4) :
    ∃ t, PrivateCursor code a t 0x2bf6 ∧ gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bf4 h.wide) h 0x2bf6 (op2bf4 h.wide).step (op2bf4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2bf6 (h : PrivateCursor code a s 0x2bf6) :
    ∃ t, PrivateCursor code a t 0x2bfb ∧ gpr t = setReg (gpr s) 0 (0x0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bf6 h.wide) h 0x2bfb (op2bf6 h.wide).step (op2bf6 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2bfb (h : PrivateCursor code a s 0x2bfb) :
    ∃ t, PrivateCursor code a t 0x2c01 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 6).toNat < 0xffc00000) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2bfb h.wide) h 0x2c01 (op2bfb h.wide).step (op2bfb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 6) (0xffc00000) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2c01 (h : PrivateCursor code a s 0x2c01) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2f23 else 0x2c07) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c01 h.wide) h (if cond s 2 then 0x2f23 else 0x2c07)
    (op2c01 h.wide).step (op2c01 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2f23 else pcAt 0x2c07) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2c07 (h : PrivateCursor code a s 0x2c07) :
    ∃ t, PrivateCursor code a t 0x2c0a ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 1 == 0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c07 h.wide) h 0x2c0a (op2c07 h.wide).step (op2c07 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (0x1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step2c0a (h : PrivateCursor code a s 0x2c0a) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2f23 else 0x2c10) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c0a h.wide) h (if cond s 5 then 0x2f23 else 0x2c10)
    (op2c0a h.wide).step (op2c0a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2f23 else pcAt 0x2c10) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2c10 (h : PrivateCursor code a s 0x2c10) :
    ∃ t, PrivateCursor code a t 0x2c17 ∧ gpr t = setReg (gpr s) 2 (0x10002711c) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c10 h.wide) h 0x2c17 (op2c10 h.wide).step (op2c10 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c17 (h : PrivateCursor code a s 0x2c17) :
    ∃ t, PrivateCursor code a t 0x2c1e ∧ gpr t = setReg (gpr s) 12 (0x1003666b0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c17 h.wide) h 0x2c1e (op2c17 h.wide).step (op2c17 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem step2c1e (h : PrivateCursor code a s 0x2c1e)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffb8) 8) :
    ∃ t, PrivateCursor code a t 0x2c22 ∧ gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + 0xffffffffffffffb8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c1e h.wide) h 0x2c22 (op2c1e h.wide).step (op2c1e h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c22 (h : PrivateCursor code a s 0x2c22) :
    ∃ t, PrivateCursor code a t 0x2c24 ∧ gpr t = setReg (gpr s) 6 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c22 h.wide) h 0x2c24 (op2c22 h.wide).step (op2c22 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c24 (h : PrivateCursor code a s 0x2c24) :
    ∃ t, PrivateCursor code a t 0x2c27 ∧ gpr t = setReg (gpr s) 1 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c24 h.wide) h 0x2c27 (op2c24 h.wide).step (op2c24 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2c27 [StackModel σ] (h : Binary.Site code s 0x2c27)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x3040 (pcAt 0x2c2c) :=
  certDirect h w 0x3040 0x2c2c 0x414 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2c2c (h : PrivateCursor code a s 0x2c2c) :
    ∃ t, PrivateCursor code a t 0x2c2e ∧ gpr t = setReg (gpr s) 6 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c2c h.wide) h 0x2c2e (op2c2c h.wide).step (op2c2c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c2e (h : PrivateCursor code a s 0x2c2e) :
    ∃ t, PrivateCursor code a t 0x2c34 ∧ gpr t = setReg (gpr s) 1 (((gpr s 6 + 0xffffffffffefffff).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c2e h.wide) h 0x2c34 (op2c2e h.wide).step (op2c2e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c34 (h : PrivateCursor code a s 0x2c34) :
    ∃ t, PrivateCursor code a t 0x2c36 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c34 h.wide) h 0x2c36 (op2c34 h.wide).step (op2c34 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c36 (h : PrivateCursor code a s 0x2c36) :
    ∃ t, PrivateCursor code a t 0x2c3c ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 1).toNat < 0xfff00000) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c36 h.wide) h 0x2c3c (op2c36 h.wide).step (op2c36 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (0xfff00000) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2c3c (h : PrivateCursor code a s 0x2c3c) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2f21 else 0x2c42) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c3c h.wide) h (if cond s 2 then 0x2f21 else 0x2c42)
    (op2c3c h.wide).step (op2c3c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2f21 else pcAt 0x2c42) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2c42 (h : PrivateCursor code a s 0x2c42)
    (rd : DataReadable s 0x1003666b0 1) :
    ∃ t, PrivateCursor code a t 0x2c48 ∧ gpr t = setReg (gpr s) 1 (mergeGPR 8 (memLoad s.external 0x1003666b0 8) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c42 h.wide) h 0x2c48 (op2c42 h.wide).step (op2c42 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c48 (h : PrivateCursor code a s 0x2c48) :
    ∃ t, PrivateCursor code a t 0x2c4a ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 1 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c48 h.wide) h 0x2c4a (op2c48 h.wide).step (op2c48 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 1 &&& octet s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2c4a (h : PrivateCursor code a s 0x2c4a) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2f21 else 0x2c50) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c4a h.wide) h (if cond s 4 then 0x2f21 else 0x2c50)
    (op2c4a h.wide).step (op2c4a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2f21 else pcAt 0x2c50) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2c50 (h : PrivateCursor code a s 0x2c50) :
    ∃ t, PrivateCursor code a t 0x2c53 ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((octet s 1).toNat ≤ 0x8) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c50 h.wide) h 0x2c53 (op2c50 h.wide).step (op2c50 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) (0x8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem step2c53 (h : PrivateCursor code a s 0x2c53) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x2f21 else 0x2c59) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c53 h.wide) h (if cond s 7 then 0x2f21 else 0x2c59)
    (op2c53 h.wide).step (op2c53 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2f21 else pcAt 0x2c59) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2c59 (h : PrivateCursor code a s 0x2c59) :
    ∃ t, PrivateCursor code a t 0x2c5e ∧ gpr t = setReg (gpr s) 2 (0x0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c59 h.wide) h 0x2c5e (op2c59 h.wide).step (op2c59 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2c5e (h : Binary.Site code s 0x2c5e) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertPut s t 0x2c62 (gpr s 5 + 0xffffffffffffffc8) (gpr s 6) := by
  refine certPutBlock (pin := pinned2c5e h.wide) (n := 64) h 0x2c62 w (gpr s 6)
    (op2c5e h.wide).step (op2c5e h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2c5e,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2c5e,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2c62 (h : PrivateCursor code a s 0x2c62) :
    ∃ t, PrivateCursor code a t 0x2c65 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 6 == 0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c62 h.wide) h 0x2c65 (op2c62 h.wide).step (op2c62 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 6) (0x1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step2c65 (h : PrivateCursor code a s 0x2c65) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2f23 else 0x2c6b) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c65 h.wide) h (if cond s 4 then 0x2f23 else 0x2c6b)
    (op2c65 h.wide).step (op2c65 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2f23 else pcAt 0x2c6b) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2c6b (h : Binary.Site code s 0x2c6b) (w : DataWritable s (gpr s 5 + 0xffffffffffffffb0) 8) :
    ∃ t, CertPut s t 0x2c6f (gpr s 5 + 0xffffffffffffffb0) (gpr s 3) := by
  refine certPutBlock (pin := pinned2c6b h.wide) (n := 64) h 0x2c6f w (gpr s 3)
    (op2c6b h.wide).step (op2c6b h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2c6b,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2c6b,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2c6f (h : PrivateCursor code a s 0x2c6f) :
    ∃ t, PrivateCursor code a t 0x2c75 ∧ gpr t = setReg (gpr s) 13 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c6f h.wide) h 0x2c75 (op2c6f h.wide).step (op2c6f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c75 (h : PrivateCursor code a s 0x2c75) :
    ∃ t, PrivateCursor code a t 0x2c7c ∧ gpr t = setReg (gpr s) 2 (0x1004666b0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c75 h.wide) h 0x2c7c (op2c75 h.wide).step (op2c75 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c7c (h : PrivateCursor code a s 0x2c7c) :
    ∃ t, PrivateCursor code a t 0x2c7e ∧ gpr t = setReg (gpr s) 6 ((dword s 6 ^^^ dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c7c h.wide) h 0x2c7e (op2c7c h.wide).step (op2c7c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem step2c7e (h : Binary.Site code s 0x2c7e) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd4) 4) :
    ∃ t, CertPut s t 0x2c85 (gpr s 5 + 0xffffffffffffffd4) (0x0#32) := by
  refine certPutBlock (pin := pinned2c7e h.wide) (n := 32) h 0x2c85 w (0x0#32)
    (op2c7e h.wide).step (op2c7e h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2c7e,ToolsArgs.certifyAt,movM32Imm32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2c7e,ToolsArgs.certifyAt,movM32Imm32Effect]) rfl

theorem step2c85 (h : PrivateCursor code a s 0x2c85)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, PrivateCursor code a t 0x2c89 ∧ gpr t = setReg (gpr s) 15 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c85 h.wide) h 0x2c89 (op2c85 h.wide).step (op2c85 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c89 (h : PrivateCursor code a s 0x2c89) :
    ∃ t, PrivateCursor code a t 0x2c8c ∧ gpr t = setReg (gpr s) 1 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c89 h.wide) h 0x2c8c (op2c89 h.wide).step (op2c89 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c8c (h : PrivateCursor code a s 0x2c8c) :
    ∃ t, PrivateCursor code a t 0x2c90 ∧ gpr t = setReg (gpr s) 1 (gpr s 1 <<< (0x4 : Nat)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c8c h.wide) h 0x2c90 (op2c8c h.wide).step (op2c8c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2c90 (h : PrivateCursor code a s 0x2c90) :
    ∃ t, PrivateCursor code a t 0x2c93 ∧ gpr t = setReg (gpr s) 0 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c90 h.wide) h 0x2c93 (op2c90 h.wide).step (op2c90 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step2c93 (h : PrivateCursor code a s 0x2c93)
    (rd : DataReadable s (gpr s 0 + (gpr s 12 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2c98 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 0 + (gpr s 12 <<< (0 : Nat)) + 0x0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c93 h.wide) h 0x2c98 (op2c93 h.wide).step (op2c93 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step2c98 (h : Binary.Site code s 0x2c98) (w : DataWritable s (gpr s 1 + (gpr s 2 <<< (0 : Nat)) + 0x0) 4) :
    ∃ t, CertPut s t 0x2c9b (gpr s 1 + (gpr s 2 <<< (0 : Nat)) + 0x0) (dword s 0) := by
  refine certPutBlock (pin := pinned2c98 h.wide) (n := 32) h 0x2c9b w (dword s 0)
    (op2c98 h.wide).step (op2c98 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2c98,ToolsArgs.certifyAt,movM32R32LowEffect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2c98,ToolsArgs.certifyAt,movM32R32LowEffect]) rfl

omit [DataModel σ] in
theorem step2c9b (h : PrivateCursor code a s 0x2c9b) :
    ∃ t, PrivateCursor code a t 0x2c9e ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((dword s 0).toNat ≤ 0x7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c9b h.wide) h 0x2c9e (op2c9b h.wide).step (op2c9b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (0x7) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem step2c9e (h : PrivateCursor code a s 0x2c9e) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x2f1f else 0x2ca4) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2c9e h.wide) h (if cond s 7 then 0x2f1f else 0x2ca4)
    (op2c9e h.wide).step (op2c9e h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2f1f else pcAt 0x2ca4) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2ca4 (h : Binary.Site code s 0x2ca4) (w : DataWritable s (gpr s 5 + 0xffffffffffffffa0) 8) :
    ∃ t, CertPut s t 0x2ca8 (gpr s 5 + 0xffffffffffffffa0) (gpr s 6) := by
  refine certPutBlock (pin := pinned2ca4 h.wide) (n := 64) h 0x2ca8 w (gpr s 6)
    (op2ca4 h.wide).step (op2ca4 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2ca4,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2ca4,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2ca8 (h : PrivateCursor code a s 0x2ca8) :
    ∃ t, PrivateCursor code a t 0x2cac ∧ gpr t = setReg (gpr s) 3 (((gpr s 13 + 0x1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ca8 h.wide) h 0x2cac (op2ca8 h.wide).step (op2ca8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2cac (h : PrivateCursor code a s 0x2cac) :
    ∃ t, PrivateCursor code a t 0x2cae ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 0 == 0x7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cac h.wide) h 0x2cae (op2cac h.wide).step (op2cac h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) (0x7) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step2cae (h : PrivateCursor code a s 0x2cae) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2dfe else 0x2cb4) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cae h.wide) h (if cond s 4 then 0x2dfe else 0x2cb4)
    (op2cae h.wide).step (op2cae h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2dfe else pcAt 0x2cb4) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2cb4 (h : PrivateCursor code a s 0x2cb4) :
    ∃ t, PrivateCursor code a t 0x2cb7 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 3 == dword s 15) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cb4 h.wide) h 0x2cb7 (op2cb4 h.wide).step (op2cb4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 3) (dword s 15) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step2cb7 (h : PrivateCursor code a s 0x2cb7) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2f1f else 0x2cbd) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cb7 h.wide) h (if cond s 4 then 0x2f1f else 0x2cbd)
    (op2cb7 h.wide).step (op2cb7 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2f1f else pcAt 0x2cbd) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2cbd (h : PrivateCursor code a s 0x2cbd) :
    ∃ t, PrivateCursor code a t 0x2cc1 ∧ gpr t = setReg (gpr s) 13 ((dword s 13 + 0x2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cbd h.wide) h 0x2cc1 (op2cbd h.wide).step (op2cbd h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2cc1 (h : PrivateCursor code a s 0x2cc1) :
    ∃ t, PrivateCursor code a t 0x2cc3 ∧ gpr t = setReg (gpr s) 0 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cc1 h.wide) h 0x2cc3 (op2cc1 h.wide).step (op2cc1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step2cc3 (h : PrivateCursor code a s 0x2cc3)
    (rd : DataReadable s (gpr s 0 + (gpr s 12 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2cc7 ∧ gpr t = setReg (gpr s) 8 (mergeGPR 8 (memLoad s.external (gpr s 0 + (gpr s 12 <<< (0 : Nat)) + 0x0) 8) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cc3 h.wide) h 0x2cc7 (op2cc3 h.wide).step (op2cc3 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 8) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2cc7 (h : PrivateCursor code a s 0x2cc7) :
    ∃ t, PrivateCursor code a t 0x2cca ∧ gpr t = setReg (gpr s) 0 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cc7 h.wide) h 0x2cca (op2cc7 h.wide).step (op2cc7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
