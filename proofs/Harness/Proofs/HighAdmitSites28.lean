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

theorem restore [StackModel σ] {rax rdx : Word}
    (p6 : ProtectedExit code s t 0x2883 true 6 m rax rdx) (away : PrivatePC (stackTop s)) :
    ∃ u, Back s u rax rdx ∧ u.external = m ∧ ProtectedWalk s u := by
  obtain ⟨t5,p5⟩ := p6.pop (by decide) 0x2884 1
    (op2883 p6.wide).step (op2883 p6.wide).writes rfl rfl rfl
    (rawPin := pinned2883 p6.wide)
  obtain ⟨t4,p4⟩ := p5.pop (by decide) 0x2886 2
    (op2884 p5.wide).step (op2884 p5.wide).writes rfl rfl rfl
    (rawPin := pinned2884 p5.wide)
  obtain ⟨t3,p3⟩ := p4.pop (by decide) 0x2888 2
    (op2886 p4.wide).step (op2886 p4.wide).writes rfl rfl rfl
    (rawPin := pinned2886 p4.wide)
  obtain ⟨t2,p2⟩ := p3.pop (by decide) 0x288a 2
    (op2888 p3.wide).step (op2888 p3.wide).writes rfl rfl rfl
    (rawPin := pinned2888 p3.wide)
  obtain ⟨t1,p1⟩ := p2.pop (by decide) 0x288c 2
    (op288a p2.wide).step (op288a p2.wide).writes rfl rfl rfl
    (rawPin := pinned288a p2.wide)
  obtain ⟨t0,p0⟩ := p1.pop (by decide) 0x288d 1
    (op288c p1.wide).step (op288c p1.wide).writes rfl rfl rfl
    (rawPin := pinned288c p1.wide)
  exact p0.leave rfl rfl away (pin := pinned288d p0.wide)

omit [DataModel σ] in
theorem at2801 (h : PrivateCursor code a s 0x2801) :
    ∃ t, PrivateCursor code a t 0x2803 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2801 h.wide) h 0x2803 (op2801 h.wide).step (op2801 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at2803 (h : PrivateCursor code a s 0x2803) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x2805) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2803 h.wide) h (if cond s 5 then 0x2877 else 0x2805)
    (op2803 h.wide).step (op2803 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x2805) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2805 (h : PrivateCursor code a s 0x2805) :
    ∃ t, PrivateCursor code a t 0x280d ∧ gpr t = setReg (gpr s) 0 ((gpr s 12 + 0x254)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2805 h.wide) h 0x280d (op2805 h.wide).step (op2805 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at280d (h : PrivateCursor code a s 0x280d) :
    ∃ t, PrivateCursor code a t 0x2811 ∧ gpr t = setReg (gpr s) 7 ((gpr s 5 + 0xffffffffffffffc8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned280d h.wide) h 0x2811 (op280d h.wide).step (op280d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at2811 (h : Binary.Site code s 0x2811) (w : DataWritable s (gpr s 7 + 0x0) 8) :
    ∃ t, CertPut s t 0x2814 (gpr s 7 + 0x0) (gpr s 0) := by
  refine certPutBlock (pin := pinned2811 h.wide) (n := 64) h 0x2814 w (gpr s 0)
    (op2811 h.wide).step (op2811 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2811,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2811,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2814 (h : PrivateCursor code a s 0x2814) :
    ∃ t, PrivateCursor code a t 0x281b ∧ gpr t = setReg (gpr s) 0 (((gpr s 14 + 0xfffffffffffffdac).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2814 h.wide) h 0x281b (op2814 h.wide).step (op2814 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at281b (h : Binary.Site code s 0x281b) (w : DataWritable s (gpr s 7 + 0x8) 4) :
    ∃ t, CertPut s t 0x281e (gpr s 7 + 0x8) (dword s 0) := by
  refine certPutBlock (pin := pinned281b h.wide) (n := 32) h 0x281e w (dword s 0)
    (op281b h.wide).step (op281b h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op281b,ToolsArgs.certifyAt,movM32R32LowEffect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op281b,ToolsArgs.certifyAt,movM32R32LowEffect]) rfl

omit [DataModel σ] in
theorem at281e (h : PrivateCursor code a s 0x281e) :
    ∃ t, PrivateCursor code a t 0x2821 ∧ gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned281e h.wide) h 0x2821 (op281e h.wide).step (op281e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2821 (h : PrivateCursor code a s 0x2821) :
    ∃ t, PrivateCursor code a t 0x2826 ∧ gpr t = setReg (gpr s) 6 (0x200000) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2821 h.wide) h 0x2826 (op2821 h.wide).step (op2821 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2826 (h : PrivateCursor code a s 0x2826) :
    ∃ t, PrivateCursor code a t 0x2828 ∧ gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2826 h.wide) h 0x2828 (op2826 h.wide).step (op2826 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at2828 [StackModel σ] (h : Binary.Site code s 0x2828)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2a5b (pcAt 0x282d) :=
  certDirect (pin := pinned2828 h.wide) h w 0x2a5b 0x282d 0x22e rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at282d (h : PrivateCursor code a s 0x282d) :
    ∃ t, PrivateCursor code a t 0x282f ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned282d h.wide) h 0x282f (op282d h.wide).step (op282d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at282f (h : PrivateCursor code a s 0x282f) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x287a else 0x2831) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned282f h.wide) h (if cond s 4 then 0x287a else 0x2831)
    (op282f h.wide).step (op282f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x287a else pcAt 0x2831) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2831 (h : PrivateCursor code a s 0x2831)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, PrivateCursor code a t 0x2835 ∧ gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + 0xffffffffffffffd0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2831 h.wide) h 0x2835 (op2831 h.wide).step (op2831 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2835 (h : PrivateCursor code a s 0x2835) :
    ∃ t, PrivateCursor code a t 0x283a ∧ gpr t = setReg (gpr s) 2 (0x0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2835 h.wide) h 0x283a (op2835 h.wide).step (op2835 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at283a (h : PrivateCursor code a s 0x283a) :
    ∃ t, PrivateCursor code a t 0x283e ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 15).toNat < 0x3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned283a h.wide) h 0x283e (op283a h.wide).step (op283a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (0x3) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at283e (h : PrivateCursor code a s 0x283e) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x287c else 0x2840) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned283e h.wide) h (if cond s 2 then 0x287c else 0x2840)
    (op283e h.wide).step (op283e h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x287c else pcAt 0x2840) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2840 (h : PrivateCursor code a s 0x2840)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, PrivateCursor code a t 0x2844 ∧ gpr t = setReg (gpr s) 13 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2840 h.wide) h 0x2844 (op2840 h.wide).step (op2840 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2844 (h : PrivateCursor code a s 0x2844) :
    ∃ t, PrivateCursor code a t 0x284b ∧ gpr t = setReg (gpr s) 6 (0x10002720c) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2844 h.wide) h 0x284b (op2844 h.wide).step (op2844 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at284b (h : PrivateCursor code a s 0x284b) :
    ∃ t, PrivateCursor code a t 0x2850 ∧ gpr t = setReg (gpr s) 2 (0x3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned284b h.wide) h 0x2850 (op284b h.wide).step (op284b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2850 (h : PrivateCursor code a s 0x2850) :
    ∃ t, PrivateCursor code a t 0x2853 ∧ gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2850 h.wide) h 0x2853 (op2850 h.wide).step (op2850 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at2853 [StackModel σ] (h : Binary.Site code s 0x2853)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2858) :=
  certDirect (pin := pinned2853 h.wide) h w 0x9e 0x2858 0xffffd846 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2858 (h : PrivateCursor code a s 0x2858) :
    ∃ t, PrivateCursor code a t 0x285a ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2858 h.wide) h 0x285a (op2858 h.wide).step (op2858 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at285a (h : PrivateCursor code a s 0x285a) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x285c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned285a h.wide) h (if cond s 5 then 0x2877 else 0x285c)
    (op285a h.wide).step (op285a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x285c) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at285c (h : PrivateCursor code a s 0x285c) :
    ∃ t, PrivateCursor code a t 0x2860 ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + 0x3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned285c h.wide) h 0x2860 (op285c h.wide).step (op285c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2860 (h : PrivateCursor code a s 0x2860) :
    ∃ t, PrivateCursor code a t 0x2864 ∧ gpr t = setReg (gpr s) 15 ((dword s 15 + 0xfffffffd).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2860 h.wide) h 0x2864 (op2860 h.wide).step (op2860 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2864 (h : PrivateCursor code a s 0x2864) :
    ∃ t, PrivateCursor code a t 0x2867 ∧ gpr t = setReg (gpr s) 14 ((dword s 14 - dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2864 h.wide) h 0x2867 (op2864 h.wide).step (op2864 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem at2867 (h : Binary.Site code s 0x2867) (w : DataWritable s 0x1003666a0 4) :
    ∃ t, CertPut s t 0x286e 0x1003666a0 (dword s 14) := by
  refine certPutBlock (pin := pinned2867 h.wide) (n := 32) h 0x286e w (dword s 14)
    (op2867 h.wide).step (op2867 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2867,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2867,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at286e (h : PrivateCursor code a s 0x286e) :
    ∃ t, PrivateCursor code a t 0x2875 ∧
      gpr t = gpr s ∧ cond t 3 = !decide ((dword s 15).toNat < 0x748) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned286e h.wide) h 0x2875 (op286e h.wide).step (op286e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (0x748) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]; rfl

theorem at2875 (h : PrivateCursor code a s 0x2875) :
    ∃ t, PrivateCursor code a t (if cond s 3 then 0x288e else 0x2877) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2875 h.wide) h (if cond s 3 then 0x288e else 0x2877)
    (op2875 h.wide).step (op2875 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 3 then pcAt 0x288e else pcAt 0x2877) = _; cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2877 (h : PrivateCursor code a s 0x2877) :
    ∃ t, PrivateCursor code a t 0x287a ∧ gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2877 h.wide) h 0x287a (op2877 h.wide).step (op2877 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at287a (h : PrivateCursor code a s 0x287a) :
    ∃ t, PrivateCursor code a t 0x287c ∧ gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned287a h.wide) h 0x287c (op287a h.wide).step (op287a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at287c (h : PrivateCursor code a s 0x287c) :
    ∃ t, PrivateCursor code a t 0x287f ∧ gpr t = setReg (gpr s) 0 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned287c h.wide) h 0x287f (op287c h.wide).step (op287c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at287f (h : PrivateCursor code a s 0x287f) :
    ∃ t, PrivateCursor code a t 0x2883 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 + 0x48) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned287f h.wide) h 0x2883 (op287f h.wide).step (op287f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 4) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at288e (h : PrivateCursor code a s 0x288e) :
    ∃ t, PrivateCursor code a t 0x2895 ∧ gpr t = setReg (gpr s) 6 (0x1000282d0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned288e h.wide) h 0x2895 (op288e h.wide).step (op288e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2895 (h : PrivateCursor code a s 0x2895) :
    ∃ t, PrivateCursor code a t 0x289a ∧ gpr t = setReg (gpr s) 2 (0x748) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2895 h.wide) h 0x289a (op2895 h.wide).step (op2895 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at289a (h : PrivateCursor code a s 0x289a) :
    ∃ t, PrivateCursor code a t 0x289d ∧ gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned289a h.wide) h 0x289d (op289a h.wide).step (op289a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at289d [StackModel σ] (h : Binary.Site code s 0x289d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x28a2) :=
  certDirect (pin := pinned289d h.wide) h w 0x9e 0x28a2 0xffffd7fc rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at28a2 (h : PrivateCursor code a s 0x28a2) :
    ∃ t, PrivateCursor code a t 0x28a5 ∧ gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28a2 h.wide) h 0x28a5 (op28a2 h.wide).step (op28a2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28a5 (h : PrivateCursor code a s 0x28a5) :
    ∃ t, PrivateCursor code a t 0x28a7 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28a5 h.wide) h 0x28a7 (op28a5 h.wide).step (op28a5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at28a7 (h : PrivateCursor code a s 0x28a7) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x287a else 0x28a9) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28a7 h.wide) h (if cond s 5 then 0x287a else 0x28a9)
    (op28a7 h.wide).step (op28a7 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x287a else pcAt 0x28a9) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at28a9 (h : PrivateCursor code a s 0x28a9) :
    ∃ t, PrivateCursor code a t 0x28ae ∧ gpr t = setReg (gpr s) 2 (0x0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28a9 h.wide) h 0x28ae (op28a9 h.wide).step (op28a9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28ae (h : PrivateCursor code a s 0x28ae) :
    ∃ t, PrivateCursor code a t 0x28b5 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 15 == 0x748) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28ae h.wide) h 0x28b5 (op28ae h.wide).step (op28ae h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (0x748) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at28b5 (h : PrivateCursor code a s 0x28b5) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x287c else 0x28b7) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28b5 h.wide) h (if cond s 5 then 0x287c else 0x28b7)
    (op28b5 h.wide).step (op28b5 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x287c else pcAt 0x28b7) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at28b7 (h : PrivateCursor code a s 0x28b7)
    (rd : DataReadable s 0x100466730 4) :
    ∃ t, PrivateCursor code a t 0x28bd ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external 0x100466730 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28b7 h.wide) h 0x28bd (op28b7 h.wide).step (op28b7 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28bd (h : PrivateCursor code a s 0x28bd) :
    ∃ t, PrivateCursor code a t 0x28bf ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 3 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28bd h.wide) h 0x28bf (op28bd h.wide).step (op28bd h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 3 &&& dword s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at28bf (h : PrivateCursor code a s 0x28bf) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x28f9 else 0x28c1) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28bf h.wide) h (if cond s 5 then 0x28f9 else 0x28c1)
    (op28bf h.wide).step (op28bf h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x28f9 else pcAt 0x28c1) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at28c1 (h : PrivateCursor code a s 0x28c1)
    (rd : DataReadable s 0x1003666a0 4) :
    ∃ t, PrivateCursor code a t 0x28c8 ∧ gpr t = setReg (gpr s) 14 ((memLoad s.external 0x1003666a0 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28c1 h.wide) h 0x28c8 (op28c1 h.wide).step (op28c1 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28c8 (h : PrivateCursor code a s 0x28c8) :
    ∃ t, PrivateCursor code a t 0x28cd ∧ gpr t = setReg (gpr s) 1 (0x400000) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28c8 h.wide) h 0x28cd (op28c8 h.wide).step (op28c8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28cd (h : PrivateCursor code a s 0x28cd) :
    ∃ t, PrivateCursor code a t 0x28d0 ∧ gpr t = setReg (gpr s) 1 (gpr s 1 - gpr s 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28cd h.wide) h 0x28d0 (op28cd h.wide).step (op28cd h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28d0 (h : PrivateCursor code a s 0x28d0) :
    ∃ t, PrivateCursor code a t 0x28d3 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((gpr s 1).toNat < (gpr s 14).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28d0 h.wide) h 0x28d3 (op28d0 h.wide).step (op28d0 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 14) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at28d3 (h : PrivateCursor code a s 0x28d3) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x28d5) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28d3 h.wide) h (if cond s 2 then 0x2877 else 0x28d5)
    (op28d3 h.wide).step (op28d3 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x28d5) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at28d5 (h : PrivateCursor code a s 0x28d5) :
    ∃ t, PrivateCursor code a t 0x28dc ∧ gpr t = setReg (gpr s) 7 (0x100466740) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28d5 h.wide) h 0x28dc (op28d5 h.wide).step (op28d5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28dc (h : PrivateCursor code a s 0x28dc) :
    ∃ t, PrivateCursor code a t 0x28df ∧ gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28dc h.wide) h 0x28df (op28dc h.wide).step (op28dc h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28df (h : PrivateCursor code a s 0x28df) :
    ∃ t, PrivateCursor code a t 0x28e2 ∧ gpr t = setReg (gpr s) 6 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28df h.wide) h 0x28e2 (op28df h.wide).step (op28df h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28e2 (h : PrivateCursor code a s 0x28e2) :
    ∃ t, PrivateCursor code a t 0x28e5 ∧ gpr t = setReg (gpr s) 2 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28e2 h.wide) h 0x28e5 (op28e2 h.wide).step (op28e2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at28e5 [StackModel σ] (h : Binary.Site code s 0x28e5)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x1f (pcAt 0x28ea) :=
  certDirect (pin := pinned28e5 h.wide) h w 0x1f 0x28ea 0xffffd735 rfl rfl rfl rfl (by decide)

theorem at28ea (h : PrivateCursor code a s 0x28ea)
    (rd : DataReadable s 0x100466730 4) :
    ∃ t, PrivateCursor code a t 0x28f0 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external 0x100466730 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28ea h.wide) h 0x28f0 (op28ea h.wide).step (op28ea h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28f0 (h : PrivateCursor code a s 0x28f0) :
    ∃ t, PrivateCursor code a t 0x28f3 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 + dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28f0 h.wide) h 0x28f3 (op28f0 h.wide).step (op28f0 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at28f3 (h : Binary.Site code s 0x28f3) (w : DataWritable s 0x100466730 4) :
    ∃ t, CertPut s t 0x28f9 0x100466730 (dword s 0) := by
  refine certPutBlock (pin := pinned28f3 h.wide) (n := 32) h 0x28f9 w (dword s 0)
    (op28f3 h.wide).step (op28f3 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op28f3,ToolsArgs.certifyAt,movM32R32LowEffect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op28f3,ToolsArgs.certifyAt,movM32R32LowEffect]) rfl

omit [DataModel σ] in
theorem at28f9 (h : PrivateCursor code a s 0x28f9) :
    ∃ t, PrivateCursor code a t 0x28fb ∧ gpr t = setReg (gpr s) 0 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28f9 h.wide) h 0x28fb (op28f9 h.wide).step (op28f9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at28fb (h : PrivateCursor code a s 0x28fb) :
    ∃ t, PrivateCursor code a t 0x2901 ∧ gpr t = setReg (gpr s) 0 (gpr s 0 + 0xffffffffffc007a7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned28fb h.wide) h 0x2901 (op28fb h.wide).step (op28fb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2901 (h : PrivateCursor code a s 0x2901) :
    ∃ t, PrivateCursor code a t 0x2907 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((gpr s 0).toNat < 0x7a8) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2901 h.wide) h 0x2907 (op2901 h.wide).step (op2901 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0x7a8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at2907 (h : PrivateCursor code a s 0x2907) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x290d) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2907 h.wide) h (if cond s 2 then 0x2877 else 0x290d)
    (op2907 h.wide).step (op2907 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x290d) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at290d (h : PrivateCursor code a s 0x290d)
    (rd : DataReadable s 0x1003666a0 4) :
    ∃ t, PrivateCursor code a t 0x2913 ∧ gpr t = setReg (gpr s) 2 ((memLoad s.external 0x1003666a0 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned290d h.wide) h 0x2913 (op290d h.wide).step (op290d h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2913 (h : PrivateCursor code a s 0x2913) :
    ∃ t, PrivateCursor code a t 0x291a ∧ gpr t = setReg (gpr s) 7 (0x1001666a0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2913 h.wide) h 0x291a (op2913 h.wide).step (op2913 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at291a (h : PrivateCursor code a s 0x291a) :
    ∃ t, PrivateCursor code a t 0x291d ∧ gpr t = setReg (gpr s) 6 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned291a h.wide) h 0x291d (op291a h.wide).step (op291a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at291d [StackModel σ] (h : Binary.Site code s 0x291d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x1f (pcAt 0x2922) :=
  certDirect (pin := pinned291d h.wide) h w 0x1f 0x2922 0xffffd6fd rfl rfl rfl rfl (by decide)

theorem at2922 (h : PrivateCursor code a s 0x2922)
    (rd : DataReadable s 0x100466730 4) :
    ∃ t, PrivateCursor code a t 0x2928 ∧ gpr t = setReg (gpr s) 7 ((memLoad s.external 0x100466730 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2922 h.wide) h 0x2928 (op2922 h.wide).step (op2922 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2928 (h : PrivateCursor code a s 0x2928) :
    ∃ t, PrivateCursor code a t 0x292f ∧ gpr t = setReg (gpr s) 13 (0x100466740) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2928 h.wide) h 0x292f (op2928 h.wide).step (op2928 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at292f (h : PrivateCursor code a s 0x292f) :
    ∃ t, PrivateCursor code a t 0x2932 ∧ gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned292f h.wide) h 0x2932 (op292f h.wide).step (op292f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2932 (h : PrivateCursor code a s 0x2932) :
    ∃ t, PrivateCursor code a t 0x2939 ∧ gpr t = setReg (gpr s) 6 (0x100028a20) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2932 h.wide) h 0x2939 (op2932 h.wide).step (op2932 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2939 (h : PrivateCursor code a s 0x2939) :
    ∃ t, PrivateCursor code a t 0x293e ∧ gpr t = setReg (gpr s) 2 (0x7a8) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2939 h.wide) h 0x293e (op2939 h.wide).step (op2939 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at293e [StackModel σ] (h : Binary.Site code s 0x293e)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x1f (pcAt 0x2943) :=
  certDirect (pin := pinned293e h.wide) h w 0x1f 0x2943 0xffffd6dc rfl rfl rfl rfl (by decide)

theorem at2943 (h : Binary.Site code s 0x2943) (w : DataWritable s 0x100166694 4) :
    ∃ t, CertPut s t 0x294d 0x100166694 (0x1#32) := by
  refine certPutBlock (pin := pinned2943 h.wide) (n := 32) h 0x294d w (0x1#32)
    (op2943 h.wide).step (op2943 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2943,ToolsArgs.certifyAt,movM32Imm32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2943,ToolsArgs.certifyAt,movM32Imm32Effect]) rfl

omit [DataModel σ] in
theorem at294d (h : PrivateCursor code a s 0x294d) :
    ∃ t, PrivateCursor code a t 0x2952 ∧ gpr t = setReg (gpr s) 2 (0x7a8) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned294d h.wide) h 0x2952 (op294d h.wide).step (op294d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2952 (h : PrivateCursor code a s 0x2952)
    (rd : DataReadable s 0x100466730 4) :
    ∃ t, PrivateCursor code a t 0x2958 ∧ gpr t = setReg (gpr s) 2 ((dword s 2 + memLoad s.external 0x100466730 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2952 h.wide) h 0x2958 (op2952 h.wide).step (op2952 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at2958 [StackModel σ] (h : PrivateCursor code a s 0x2958) :
    ∃ t, PrivateCursor code a t 0x287c ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2958 h.wide) h 0x287c (op2958 h.wide).step (op2958 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
