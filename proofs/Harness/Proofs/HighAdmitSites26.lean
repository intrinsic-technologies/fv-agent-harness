import Harness.Proofs.HighTextProtectedFrame
import Harness.Proofs.ProcessHighDeliverOps
import Harness.Proofs.ServiceHistoryAdmissionSites

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Ops
open ServiceElf.Transport (ProtectedWalk)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

omit [DataModel σ] in
theorem at2601 (h : PrivateCursor code a s 0x2601) :
    ∃ t, PrivateCursor code a t 0x2604 ∧ gpr t = setReg (gpr s) 2 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2601 h.wide) h 0x2604 (op2601 h.wide).step (op2601 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2604 [StackModel σ] (h : Binary.Site code s 0x2604)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2609) :=
  certDirect (pin := pinned2604 h.wide) h w 0x9e 0x2609 0xffffda95 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2609 (h : PrivateCursor code a s 0x2609) :
    ∃ t, PrivateCursor code a t 0x260b ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2609 h.wide) h 0x260b (op2609 h.wide).step (op2609 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at260b (h : PrivateCursor code a s 0x260b) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x2611) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned260b h.wide) h (if cond s 5 then 0x2877 else 0x2611)
    (op260b h.wide).step (op260b h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x2611) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2611 (h : PrivateCursor code a s 0x2611) :
    ∃ t, PrivateCursor code a t 0x2615 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 12).toNat < 0xe) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2611 h.wide) h 0x2615 (op2611 h.wide).step (op2611 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) (0xe) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at2615 (h : PrivateCursor code a s 0x2615) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x261b) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2615 h.wide) h (if cond s 2 then 0x2877 else 0x261b)
    (op2615 h.wide).step (op2615 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x261b) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at261b (h : PrivateCursor code a s 0x261b) :
    ∃ t, PrivateCursor code a t 0x261e ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + gpr s 15) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned261b h.wide) h 0x261e (op261b h.wide).step (op261b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at261e (h : PrivateCursor code a s 0x261e) :
    ∃ t, PrivateCursor code a t 0x2623 ∧ gpr t = setReg (gpr s) 2 (0xe) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned261e h.wide) h 0x2623 (op261e h.wide).step (op261e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2623 (h : PrivateCursor code a s 0x2623) :
    ∃ t, PrivateCursor code a t 0x2626 ∧ gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2623 h.wide) h 0x2626 (op2623 h.wide).step (op2623 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2626 (h : PrivateCursor code a s 0x2626) :
    ∃ t, PrivateCursor code a t 0x262d ∧ gpr t = setReg (gpr s) 6 (0x1000270eb) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2626 h.wide) h 0x262d (op2626 h.wide).step (op2626 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at262d [StackModel σ] (h : Binary.Site code s 0x262d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2632) :=
  certDirect (pin := pinned262d h.wide) h w 0x9e 0x2632 0xffffda6c rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2632 (h : PrivateCursor code a s 0x2632) :
    ∃ t, PrivateCursor code a t 0x2634 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2632 h.wide) h 0x2634 (op2632 h.wide).step (op2632 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at2634 (h : PrivateCursor code a s 0x2634) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x263a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2634 h.wide) h (if cond s 5 then 0x2877 else 0x263a)
    (op2634 h.wide).step (op2634 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x263a) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at263a (h : PrivateCursor code a s 0x263a) :
    ∃ t, PrivateCursor code a t 0x263e ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + 0xe) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned263a h.wide) h 0x263e (op263a h.wide).step (op263a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem at263e (h : Binary.Site code s 0x263e) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertPut s t 0x2642 (gpr s 5 + 0xffffffffffffffc8) (gpr s 13) := by
  refine certPutBlock (pin := pinned263e h.wide) (n := 64) h 0x2642 w (gpr s 13)
    (op263e h.wide).step (op263e h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op263e,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op263e,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2642 (h : PrivateCursor code a s 0x2642) :
    ∃ t, PrivateCursor code a t 0x2646 ∧ gpr t = setReg (gpr s) 12 ((dword s 12 + 0xfffffff2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2642 h.wide) h 0x2646 (op2642 h.wide).step (op2642 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at2646 (h : Binary.Site code s 0x2646) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, CertPut s t 0x264a (gpr s 5 + 0xffffffffffffffd0) (dword s 12) := by
  refine certPutBlock (pin := pinned2646 h.wide) (n := 32) h 0x264a w (dword s 12)
    (op2646 h.wide).step (op2646 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2646,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2646,ToolsArgs.certifyAt]) rfl

theorem at264a (h : PrivateCursor code a s 0x264a)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffb8) 8) :
    ∃ t, PrivateCursor code a t 0x264e ∧ gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + 0xffffffffffffffb8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned264a h.wide) h 0x264e (op264a h.wide).step (op264a h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at264e (h : PrivateCursor code a s 0x264e)
    (rd : DataReadable s (gpr s 0 + 0x0) 4) :
    ∃ t, PrivateCursor code a t 0x2650 ∧ gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 0 + 0x0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned264e h.wide) h 0x2650 (op264e h.wide).step (op264e h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2650 (h : PrivateCursor code a s 0x2650) :
    ∃ t, PrivateCursor code a t 0x2654 ∧ gpr t = setReg (gpr s) 7 ((gpr s 5 + 0xffffffffffffffc8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2650 h.wide) h 0x2654 (op2650 h.wide).step (op2650 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at2654 (h : PrivateCursor code a s 0x2654)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc0) 8) :
    ∃ t, PrivateCursor code a t 0x2658 ∧ gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + 0xffffffffffffffc0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2654 h.wide) h 0x2658 (op2654 h.wide).step (op2654 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at2658 [StackModel σ] (h : Binary.Site code s 0x2658)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2f5a (pcAt 0x265d) :=
  certDirect (pin := pinned2658 h.wide) h w 0x2f5a 0x265d 0x8fd rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at265d (h : PrivateCursor code a s 0x265d) :
    ∃ t, PrivateCursor code a t 0x265f ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned265d h.wide) h 0x265f (op265d h.wide).step (op265d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at265f (h : PrivateCursor code a s 0x265f) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2877 else 0x2665) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned265f h.wide) h (if cond s 4 then 0x2877 else 0x2665)
    (op265f h.wide).step (op265f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2877 else pcAt 0x2665) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2665 (h : PrivateCursor code a s 0x2665)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, PrivateCursor code a t 0x2669 ∧ gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + 0xffffffffffffffd0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2665 h.wide) h 0x2669 (op2665 h.wide).step (op2665 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2669 (h : PrivateCursor code a s 0x2669) :
    ∃ t, PrivateCursor code a t 0x266c ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 15 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2669 h.wide) h 0x266c (op2669 h.wide).step (op2669 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 15 &&& dword s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at266c (h : PrivateCursor code a s 0x266c) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2877 else 0x2672) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned266c h.wide) h (if cond s 4 then 0x2877 else 0x2672)
    (op266c h.wide).step (op266c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2877 else pcAt 0x2672) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2672 (h : PrivateCursor code a s 0x2672)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, PrivateCursor code a t 0x2676 ∧ gpr t = setReg (gpr s) 12 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2672 h.wide) h 0x2676 (op2672 h.wide).step (op2672 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2676 (h : PrivateCursor code a s 0x2676) :
    ∃ t, PrivateCursor code a t 0x267b ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2676 h.wide) h 0x267b (op2676 h.wide).step (op2676 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at267b (h : PrivateCursor code a s 0x267b) :
    ∃ t, PrivateCursor code a t 0x267e ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned267b h.wide) h 0x267e (op267b h.wide).step (op267b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at267e (h : PrivateCursor code a s 0x267e) :
    ∃ t, PrivateCursor code a t 0x2685 ∧ gpr t = setReg (gpr s) 6 (0x100027030) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned267e h.wide) h 0x2685 (op267e h.wide).step (op267e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at2685 [StackModel σ] (h : Binary.Site code s 0x2685)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x268a) :=
  certDirect (pin := pinned2685 h.wide) h w 0x9e 0x268a 0xffffda14 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at268a (h : PrivateCursor code a s 0x268a) :
    ∃ t, PrivateCursor code a t 0x268c ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned268a h.wide) h 0x268c (op268a h.wide).step (op268a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at268c (h : PrivateCursor code a s 0x268c) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x2692) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned268c h.wide) h (if cond s 5 then 0x2877 else 0x2692)
    (op268c h.wide).step (op268c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x2692) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2692 (h : PrivateCursor code a s 0x2692) :
    ∃ t, PrivateCursor code a t 0x2696 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 15).toNat < 0x2b) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2692 h.wide) h 0x2696 (op2692 h.wide).step (op2692 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (0x2b) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at2696 (h : PrivateCursor code a s 0x2696) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x269c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2696 h.wide) h (if cond s 2 then 0x2877 else 0x269c)
    (op2696 h.wide).step (op2696 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x269c) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at269c (h : PrivateCursor code a s 0x269c) :
    ∃ t, PrivateCursor code a t 0x26a1 ∧ gpr t = setReg (gpr s) 7 ((gpr s 12 + 0x1)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned269c h.wide) h 0x26a1 (op269c h.wide).step (op269c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at26a1 (h : PrivateCursor code a s 0x26a1) :
    ∃ t, PrivateCursor code a t 0x26a6 ∧ gpr t = setReg (gpr s) 2 (0x2a) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26a1 h.wide) h 0x26a6 (op26a1 h.wide).step (op26a1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at26a6 (h : Binary.Site code s 0x26a6) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc0) 8) :
    ∃ t, CertPut s t 0x26aa (gpr s 5 + 0xffffffffffffffc0) (gpr s 7) := by
  refine certPutBlock (pin := pinned26a6 h.wide) (n := 64) h 0x26aa w (gpr s 7)
    (op26a6 h.wide).step (op26a6 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op26a6,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op26a6,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at26aa (h : PrivateCursor code a s 0x26aa) :
    ∃ t, PrivateCursor code a t 0x26b1 ∧ gpr t = setReg (gpr s) 6 (0x100027669) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26aa h.wide) h 0x26b1 (op26aa h.wide).step (op26aa h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at26b1 [StackModel σ] (h : Binary.Site code s 0x26b1)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x26b6) :=
  certDirect (pin := pinned26b1 h.wide) h w 0x9e 0x26b6 0xffffd9e8 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at26b6 (h : PrivateCursor code a s 0x26b6) :
    ∃ t, PrivateCursor code a t 0x26b8 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26b6 h.wide) h 0x26b8 (op26b6 h.wide).step (op26b6 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at26b8 (h : PrivateCursor code a s 0x26b8) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x26be) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26b8 h.wide) h (if cond s 5 then 0x2877 else 0x26be)
    (op26b8 h.wide).step (op26b8 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x26be) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at26be (h : PrivateCursor code a s 0x26be) :
    ∃ t, PrivateCursor code a t 0x26c2 ∧ gpr t = setReg (gpr s) 12 (gpr s 12 + 0x2b) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26be h.wide) h 0x26c2 (op26be h.wide).step (op26be h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at26c2 (h : Binary.Site code s 0x26c2) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertPut s t 0x26c6 (gpr s 5 + 0xffffffffffffffc8) (gpr s 12) := by
  refine certPutBlock (pin := pinned26c2 h.wide) (n := 64) h 0x26c6 w (gpr s 12)
    (op26c2 h.wide).step (op26c2 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op26c2,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op26c2,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at26c6 (h : PrivateCursor code a s 0x26c6) :
    ∃ t, PrivateCursor code a t 0x26ca ∧ gpr t = setReg (gpr s) 15 ((dword s 15 + 0xffffffd5).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26c6 h.wide) h 0x26ca (op26c6 h.wide).step (op26c6 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at26ca (h : Binary.Site code s 0x26ca) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, CertPut s t 0x26ce (gpr s 5 + 0xffffffffffffffd0) (dword s 15) := by
  refine certPutBlock (pin := pinned26ca h.wide) (n := 32) h 0x26ce w (dword s 15)
    (op26ca h.wide).step (op26ca h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op26ca,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op26ca,ToolsArgs.certifyAt]) rfl

theorem at26ce (h : PrivateCursor code a s 0x26ce)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffff98) 8) :
    ∃ t, PrivateCursor code a t 0x26d2 ∧ gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + 0xffffffffffffff98) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26ce h.wide) h 0x26d2 (op26ce h.wide).step (op26ce h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at26d2 (h : PrivateCursor code a s 0x26d2)
    (rd : DataReadable s (gpr s 0 + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x26d5 ∧ gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 0 + 0x0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26d2 h.wide) h 0x26d5 (op26d2 h.wide).step (op26d2 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at26d5 (h : PrivateCursor code a s 0x26d5) :
    ∃ t, PrivateCursor code a t 0x26d9 ∧ gpr t = setReg (gpr s) 7 ((gpr s 5 + 0xffffffffffffffc8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26d5 h.wide) h 0x26d9 (op26d5 h.wide).step (op26d5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at26d9 (h : PrivateCursor code a s 0x26d9)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffa0) 8) :
    ∃ t, PrivateCursor code a t 0x26dd ∧ gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + 0xffffffffffffffa0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26d9 h.wide) h 0x26dd (op26d9 h.wide).step (op26d9 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at26dd [StackModel σ] (h : Binary.Site code s 0x26dd)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2f5a (pcAt 0x26e2) :=
  certDirect (pin := pinned26dd h.wide) h w 0x2f5a 0x26e2 0x878 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at26e2 (h : PrivateCursor code a s 0x26e2) :
    ∃ t, PrivateCursor code a t 0x26e4 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26e2 h.wide) h 0x26e4 (op26e2 h.wide).step (op26e2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at26e4 (h : PrivateCursor code a s 0x26e4) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2877 else 0x26ea) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26e4 h.wide) h (if cond s 4 then 0x2877 else 0x26ea)
    (op26e4 h.wide).step (op26e4 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2877 else pcAt 0x26ea) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at26ea (h : PrivateCursor code a s 0x26ea)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, PrivateCursor code a t 0x26ee ∧ gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + 0xffffffffffffffd0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26ea h.wide) h 0x26ee (op26ea h.wide).step (op26ea h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at26ee (h : PrivateCursor code a s 0x26ee) :
    ∃ t, PrivateCursor code a t 0x26f2 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 15).toNat < 0xa) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26ee h.wide) h 0x26f2 (op26ee h.wide).step (op26ee h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (0xa) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at26f2 (h : PrivateCursor code a s 0x26f2) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x26f8) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26f2 h.wide) h (if cond s 2 then 0x2877 else 0x26f8)
    (op26f2 h.wide).step (op26f2 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x26f8) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at26f8 (h : PrivateCursor code a s 0x26f8)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, PrivateCursor code a t 0x26fc ∧ gpr t = setReg (gpr s) 12 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26f8 h.wide) h 0x26fc (op26f8 h.wide).step (op26f8 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at26fc (h : PrivateCursor code a s 0x26fc) :
    ∃ t, PrivateCursor code a t 0x2701 ∧ gpr t = setReg (gpr s) 2 (0xa) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned26fc h.wide) h 0x2701 (op26fc h.wide).step (op26fc h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
