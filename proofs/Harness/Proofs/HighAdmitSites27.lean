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
theorem at2701 (h : PrivateCursor code a s 0x2701) :
    ∃ t, PrivateCursor code a t 0x2704 ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2701 h.wide) h 0x2704 (op2701 h.wide).step (op2701 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2704 (h : PrivateCursor code a s 0x2704) :
    ∃ t, PrivateCursor code a t 0x270b ∧ gpr t = setReg (gpr s) 6 (0x100027314) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2704 h.wide) h 0x270b (op2704 h.wide).step (op2704 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at270b [StackModel σ] (h : Binary.Site code s 0x270b)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2710) :=
  certDirect (pin := pinned270b h.wide) h w 0x9e 0x2710 0xffffd98e rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2710 (h : PrivateCursor code a s 0x2710) :
    ∃ t, PrivateCursor code a t 0x2712 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2710 h.wide) h 0x2712 (op2710 h.wide).step (op2710 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at2712 (h : PrivateCursor code a s 0x2712) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x2718) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2712 h.wide) h (if cond s 5 then 0x2877 else 0x2718)
    (op2712 h.wide).step (op2712 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x2718) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2718 (h : PrivateCursor code a s 0x2718) :
    ∃ t, PrivateCursor code a t 0x271c ∧ gpr t = setReg (gpr s) 12 (gpr s 12 + 0xa) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2718 h.wide) h 0x271c (op2718 h.wide).step (op2718 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at271c (h : Binary.Site code s 0x271c) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertPut s t 0x2720 (gpr s 5 + 0xffffffffffffffc8) (gpr s 12) := by
  refine certPutBlock (pin := pinned271c h.wide) (n := 64) h 0x2720 w (gpr s 12)
    (op271c h.wide).step (op271c h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op271c,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op271c,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2720 (h : PrivateCursor code a s 0x2720) :
    ∃ t, PrivateCursor code a t 0x2724 ∧ gpr t = setReg (gpr s) 15 ((dword s 15 + 0xfffffff6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2720 h.wide) h 0x2724 (op2720 h.wide).step (op2720 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at2724 (h : Binary.Site code s 0x2724) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, CertPut s t 0x2728 (gpr s 5 + 0xffffffffffffffd0) (dword s 15) := by
  refine certPutBlock (pin := pinned2724 h.wide) (n := 32) h 0x2728 w (dword s 15)
    (op2724 h.wide).step (op2724 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2724,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2724,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2728 (h : PrivateCursor code a s 0x2728) :
    ∃ t, PrivateCursor code a t 0x272c ∧ gpr t = setReg (gpr s) 7 ((gpr s 5 + 0xffffffffffffffc8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2728 h.wide) h 0x272c (op2728 h.wide).step (op2728 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at272c (h : PrivateCursor code a s 0x272c) :
    ∃ t, PrivateCursor code a t 0x2731 ∧ gpr t = setReg (gpr s) 6 (0x4000) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned272c h.wide) h 0x2731 (op272c h.wide).step (op272c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2731 (h : PrivateCursor code a s 0x2731) :
    ∃ t, PrivateCursor code a t 0x2736 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2731 h.wide) h 0x2736 (op2731 h.wide).step (op2731 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2736 [StackModel σ] (h : Binary.Site code s 0x2736)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a5b (pcAt 0x273b) :=
  certDirect (pin := pinned2736 h.wide) h w 0x2a5b 0x273b 0x320 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at273b (h : PrivateCursor code a s 0x273b) :
    ∃ t, PrivateCursor code a t 0x273d ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned273b h.wide) h 0x273d (op273b h.wide).step (op273b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at273d (h : PrivateCursor code a s 0x273d) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2877 else 0x2743) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned273d h.wide) h (if cond s 4 then 0x2877 else 0x2743)
    (op273d h.wide).step (op273d h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2877 else pcAt 0x2743) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2743 (h : PrivateCursor code a s 0x2743)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, PrivateCursor code a t 0x2747 ∧ gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + 0xffffffffffffffd0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2743 h.wide) h 0x2747 (op2743 h.wide).step (op2743 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2747 (h : PrivateCursor code a s 0x2747) :
    ∃ t, PrivateCursor code a t 0x274a ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 15 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2747 h.wide) h 0x274a (op2747 h.wide).step (op2747 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 15 &&& dword s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at274a (h : PrivateCursor code a s 0x274a) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2877 else 0x2750) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned274a h.wide) h (if cond s 4 then 0x2877 else 0x2750)
    (op274a h.wide).step (op274a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2877 else pcAt 0x2750) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2750 (h : PrivateCursor code a s 0x2750)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, PrivateCursor code a t 0x2754 ∧ gpr t = setReg (gpr s) 13 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2750 h.wide) h 0x2754 (op2750 h.wide).step (op2750 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2754 (h : PrivateCursor code a s 0x2754) :
    ∃ t, PrivateCursor code a t 0x2759 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2754 h.wide) h 0x2759 (op2754 h.wide).step (op2754 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2759 (h : PrivateCursor code a s 0x2759) :
    ∃ t, PrivateCursor code a t 0x275c ∧ gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2759 h.wide) h 0x275c (op2759 h.wide).step (op2759 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at275c (h : PrivateCursor code a s 0x275c) :
    ∃ t, PrivateCursor code a t 0x2763 ∧ gpr t = setReg (gpr s) 6 (0x100027030) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned275c h.wide) h 0x2763 (op275c h.wide).step (op275c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at2763 [StackModel σ] (h : Binary.Site code s 0x2763)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2768) :=
  certDirect (pin := pinned2763 h.wide) h w 0x9e 0x2768 0xffffd936 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2768 (h : PrivateCursor code a s 0x2768) :
    ∃ t, PrivateCursor code a t 0x276a ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2768 h.wide) h 0x276a (op2768 h.wide).step (op2768 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at276a (h : PrivateCursor code a s 0x276a) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x2770) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned276a h.wide) h (if cond s 5 then 0x2877 else 0x2770)
    (op276a h.wide).step (op276a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x2770) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2770 (h : PrivateCursor code a s 0x2770) :
    ∃ t, PrivateCursor code a t 0x2773 ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2770 h.wide) h 0x2773 (op2770 h.wide).step (op2770 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem at2773 (h : Binary.Site code s 0x2773) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertPut s t 0x2777 (gpr s 5 + 0xffffffffffffffc8) (gpr s 13) := by
  refine certPutBlock (pin := pinned2773 h.wide) (n := 64) h 0x2777 w (gpr s 13)
    (op2773 h.wide).step (op2773 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2773,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2773,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2777 (h : PrivateCursor code a s 0x2777) :
    ∃ t, PrivateCursor code a t 0x277a ∧ gpr t = setReg (gpr s) 15 ((dword s 15 - 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2777 h.wide) h 0x277a (op2777 h.wide).step (op2777 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at277a (h : Binary.Site code s 0x277a) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, CertPut s t 0x277e (gpr s 5 + 0xffffffffffffffd0) (dword s 15) := by
  refine certPutBlock (pin := pinned277a h.wide) (n := 32) h 0x277e w (dword s 15)
    (op277a h.wide).step (op277a h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op277a,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op277a,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at277e (h : PrivateCursor code a s 0x277e) :
    ∃ t, PrivateCursor code a t 0x2781 ∧ gpr t = setReg (gpr s) 12 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned277e h.wide) h 0x2781 (op277e h.wide).step (op277e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at2781 (h : PrivateCursor code a s 0x2781)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc0) 8) :
    ∃ t, PrivateCursor code a t 0x2785 ∧ gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + 0xffffffffffffffc0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2781 h.wide) h 0x2785 (op2781 h.wide).step (op2781 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2785 (h : PrivateCursor code a s 0x2785) :
    ∃ t, PrivateCursor code a t 0x2788 ∧ gpr t = setReg (gpr s) 12 (gpr s 12 - gpr s 6) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2785 h.wide) h 0x2788 (op2785 h.wide).step (op2785 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2788 (h : PrivateCursor code a s 0x2788) :
    ∃ t, PrivateCursor code a t 0x278b ∧ gpr t = setReg (gpr s) 2 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2788 h.wide) h 0x278b (op2788 h.wide).step (op2788 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at278b (h : PrivateCursor code a s 0x278b)
    (rd : DataReadable s 0x100466730 4) :
    ∃ t, PrivateCursor code a t 0x2791 ∧ gpr t = setReg (gpr s) 7 ((memLoad s.external 0x100466730 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned278b h.wide) h 0x2791 (op278b h.wide).step (op278b h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2791 (h : PrivateCursor code a s 0x2791) :
    ∃ t, PrivateCursor code a t 0x2796 ∧ gpr t = setReg (gpr s) 0 (0x400000) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2791 h.wide) h 0x2796 (op2791 h.wide).step (op2791 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2796 (h : PrivateCursor code a s 0x2796) :
    ∃ t, PrivateCursor code a t 0x2799 ∧ gpr t = setReg (gpr s) 0 (gpr s 0 - gpr s 7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2796 h.wide) h 0x2799 (op2796 h.wide).step (op2796 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2799 (h : PrivateCursor code a s 0x2799) :
    ∃ t, PrivateCursor code a t 0x279c ∧
      gpr t = gpr s ∧ cond t 2 = decide ((gpr s 0).toNat < (gpr s 2).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2799 h.wide) h 0x279c (op2799 h.wide).step (op2799 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at279c (h : PrivateCursor code a s 0x279c) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x27a2) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned279c h.wide) h (if cond s 2 then 0x2877 else 0x27a2)
    (op279c h.wide).step (op279c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x27a2) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at27a2 (h : PrivateCursor code a s 0x27a2) :
    ∃ t, PrivateCursor code a t 0x27a9 ∧ gpr t = setReg (gpr s) 0 (0x100466740) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27a2 h.wide) h 0x27a9 (op27a2 h.wide).step (op27a2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at27a9 (h : PrivateCursor code a s 0x27a9) :
    ∃ t, PrivateCursor code a t 0x27ac ∧ gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27a9 h.wide) h 0x27ac (op27a9 h.wide).step (op27a9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem at27ac [StackModel σ] (h : Binary.Site code s 0x27ac)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x1f (pcAt 0x27b1) :=
  certDirect (pin := pinned27ac h.wide) h w 0x1f 0x27b1 0xffffd86e rfl rfl rfl rfl (by decide)

theorem at27b1 (h : Binary.Site code s 0x27b1) (l : Layout s.external)
    (ok : Writable (0x100466730) 4) :
    ∃ t, CertPut s t 0x27b8 (0x100466730) (memLoad s.external 0x100466730 32 + dword s 12) := by
  refine certPutBlock (pin := pinned27b1 h.wide) (n := 32) h 0x27b8 (l.write ok) (memLoad s.external 0x100466730 32 + dword s 12)
    (op27b1 h.wide).step (op27b1 h.wide).writes ⟨h.rip,l.write ok,l.rmw _ _ ok⟩
    rfl rfl (by simp only [op27b1,ToolsArgs.certifyAt,addMREffect,applyWrites,List.foldl_cons,List.foldl_nil,Write.apply,Operand.write,Operand.read]; rfl) rfl ?_
  intro t e r
  exact e.agrees.agree (.reg r)
    (by simp [op27b1,ToolsArgs.certifyAt]) rfl

theorem at27b8 (h : PrivateCursor code a s 0x27b8)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffa8) 8) :
    ∃ t, PrivateCursor code a t 0x27bc ∧ gpr t = setReg (gpr s) 12 (memLoad s.external (gpr s 5 + 0xffffffffffffffa8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27b8 h.wide) h 0x27bc (op27b8 h.wide).step (op27b8 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at27bc (h : PrivateCursor code a s 0x27bc)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffb0) 8) :
    ∃ t, PrivateCursor code a t 0x27c0 ∧ gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + 0xffffffffffffffb0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27bc h.wide) h 0x27c0 (op27bc h.wide).step (op27bc h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at27c0 (h : PrivateCursor code a s 0x27c0) :
    ∃ t, PrivateCursor code a t 0x27c3 ∧ gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27c0 h.wide) h 0x27c3 (op27c0 h.wide).step (op27c0 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at27c3 (h : PrivateCursor code a s 0x27c3)
    (rd : DataReadable s 0x1003666b0 1) :
    ∃ t, PrivateCursor code a t 0x27ca ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external 0x1003666b0 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27c3 h.wide) h 0x27ca (op27c3 h.wide).step (op27c3 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at27ca (h : PrivateCursor code a s 0x27ca)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffb8) 8) :
    ∃ t, PrivateCursor code a t 0x27ce ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + 0xffffffffffffffb8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27ca h.wide) h 0x27ce (op27ca h.wide).step (op27ca h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at27ce (h : PrivateCursor code a s 0x27ce) :
    ∃ t, PrivateCursor code a t 0x27d2 ∧ gpr t = setReg (gpr s) 1 (gpr s 1 + 0x10) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27ce h.wide) h 0x27d2 (op27ce h.wide).step (op27ce h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at27d2 (h : PrivateCursor code a s 0x27d2) :
    ∃ t, PrivateCursor code a t 0x27d5 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((gpr s 2).toNat < (gpr s 0).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27d2 h.wide) h 0x27d5 (op27d2 h.wide).step (op27d2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at27d5 (h : PrivateCursor code a s 0x27d5) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2462 else 0x27db) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27d5 h.wide) h (if cond s 2 then 0x2462 else 0x27db)
    (op27d5 h.wide).step (op27d5 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2462 else pcAt 0x27db) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at27db [StackModel σ] (h : PrivateCursor code a s 0x27db) :
    ∃ t, PrivateCursor code a t 0x2864 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27db h.wide) h 0x2864 (op27db h.wide).step (op27db h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at27e0 (h : PrivateCursor code a s 0x27e0) :
    ∃ t, PrivateCursor code a t 0x27e7 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 14).toNat < 0x254) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27e0 h.wide) h 0x27e7 (op27e0 h.wide).step (op27e0 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) (0x254) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at27e7 (h : PrivateCursor code a s 0x27e7) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x27ed) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27e7 h.wide) h (if cond s 2 then 0x2877 else 0x27ed)
    (op27e7 h.wide).step (op27e7 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x27ed) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at27ed (h : PrivateCursor code a s 0x27ed) :
    ∃ t, PrivateCursor code a t 0x27f4 ∧ gpr t = setReg (gpr s) 6 (0x100028070) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27ed h.wide) h 0x27f4 (op27ed h.wide).step (op27ed h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at27f4 (h : PrivateCursor code a s 0x27f4) :
    ∃ t, PrivateCursor code a t 0x27f9 ∧ gpr t = setReg (gpr s) 2 (0x254) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27f4 h.wide) h 0x27f9 (op27f4 h.wide).step (op27f4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at27f9 (h : PrivateCursor code a s 0x27f9) :
    ∃ t, PrivateCursor code a t 0x27fc ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned27f9 h.wide) h 0x27fc (op27f9 h.wide).step (op27f9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at27fc [StackModel σ] (h : Binary.Site code s 0x27fc)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2801) :=
  certDirect (pin := pinned27fc h.wide) h w 0x9e 0x2801 0xffffd89d rfl rfl rfl rfl (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
