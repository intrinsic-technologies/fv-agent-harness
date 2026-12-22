import Harness.Proofs.ServiceHistoryFrame

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

open Ops

def code : Region := ⟨0x2f5a, [
  0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,0x50,0x41,0x89,
  0xd7,0x49,0x89,0xf6,0x48,0x89,0xfb,0x48,0x8d,0x35,0x46,0x46,0x2,0x0,0xba,0x1,
  0x0,0x0,0x0,0xe8,0x98,0xfa,0xff,0xff,0x85,0xc0,0xf,0x84,0xa5,0x0,0x0,0x0,
  0x45,0x85,0xff,0xf,0x84,0x86,0x0,0x0,0x0,0x45,0x89,0xfc,0x45,0x31,0xff,0x4c,
  0x8d,0x2d,0x30,0x62,0x2,0x0,0x43,0xf,0xb6,0x4,0x3e,0x88,0x45,0xd7,0x48,0x83,
  0xf8,0x1f,0x77,0x2b,0xc7,0x45,0xd1,0x5c,0x75,0x30,0x30,0x89,0xc1,0xc1,0xe9,0x4,
  0x42,0x8a,0xc,0x29,0x88,0x4d,0xd5,0x83,0xe0,0xf,0x42,0x8a,0x4,0x28,0x88,0x45,
  0xd6,0x48,0x89,0xdf,0x48,0x8d,0x75,0xd1,0xba,0x6,0x0,0x0,0x0,0xeb,0x2f,0x48,
  0x83,0xf8,0x5c,0x74,0x5,0x83,0xf8,0x22,0x75,0x18,0x48,0x89,0xdf,0x48,0x8d,0x35,
  0x22,0x42,0x2,0x0,0xba,0x1,0x0,0x0,0x0,0xe8,0x22,0xfa,0xff,0xff,0x85,0xc0,
  0x74,0x33,0x48,0x89,0xdf,0x48,0x8d,0x75,0xd7,0xba,0x1,0x0,0x0,0x0,0xe8,0x0d,
  0xfa,0xff,0xff,0x85,0xc0,0x74,0x1e,0x49,0xff,0xc7,0x4d,0x39,0xfc,0x75,0x87,0x48,
  0x8d,0x35,0x9e,0x45,0x2,0x0,0x48,0x89,0xdf,0xba,0x1,0x0,0x0,0x0,0xe8,0xed,
  0xf9,0xff,0xff,0xeb,0x2,0x31,0xc0,0x48,0x83,0xc4,0x8,0x5b,0x41,0x5c,0x41,0x5d,
  0x41,0x5e,0x41,0x5f,0x5d,0xc3]⟩

theorem found : code.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

omit [DataModel σ] in
theorem at2f5b (h : Cursor code a s 0x2f5b) :
    ∃ t, Cursor code a t 0x2f5e ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f5e (op2f5b h.wide).step (op2f5b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 5) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem save [StackModel σ] [Separate σ] (h : Binary.Site code s 0x2f5a) (st : Start s) :
    ∃ t, Saving code s t 0x2f67 true 6 ∧ gpr t 5 = slotSP s 1 := by
  have p0 := beginSave (full := true) h st
  obtain ⟨t1,p1,_⟩ := p0.push found (by decide) rfl 0x2f5b 1
    (op2f5a h.wide).step (op2f5a h.wide).writes rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := at2f5b p1.toSite.start
  have top := p1.sp
  have p1 := p1.bp pb gb
  obtain ⟨t2,p2,bp2⟩ := p1.push found (by decide) (p1.keep _ (by decide) (by decide)) 0x2f60 2
    (op2f5e h.wide).step (op2f5e h.wide).writes rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := p2.push found (by decide) (p2.keep _ (by decide) (by decide)) 0x2f62 2
    (op2f60 h.wide).step (op2f60 h.wide).writes rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := p3.push found (by decide) (p3.keep _ (by decide) (by decide)) 0x2f64 2
    (op2f62 h.wide).step (op2f62 h.wide).writes rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := p4.push found (by decide) (p4.keep _ (by decide) (by decide)) 0x2f66 2
    (op2f64 h.wide).step (op2f64 h.wide).writes rfl rfl rfl
  obtain ⟨t6,p6,bp6⟩ := p5.push found (by decide) (p5.keep _ (by decide) (by decide)) 0x2f67 1
    (op2f66 h.wide).step (op2f66 h.wide).writes rfl rfl rfl
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact top

theorem restore [StackModel σ] {rax rdx : Word}
    (p6 : Exit code s t 0x3035 true 6 m rax rdx) :
    ∃ u, Back s u rax rdx ∧ u.external = m := by
  obtain ⟨t5,p5⟩ := p6.pop (by decide) 0x3036 1
    (op3035 p6.wide).step (op3035 p6.wide).writes rfl rfl rfl
  obtain ⟨t4,p4⟩ := p5.pop (by decide) 0x3038 2
    (op3036 p5.wide).step (op3036 p5.wide).writes rfl rfl rfl
  obtain ⟨t3,p3⟩ := p4.pop (by decide) 0x303a 2
    (op3038 p4.wide).step (op3038 p4.wide).writes rfl rfl rfl
  obtain ⟨t2,p2⟩ := p3.pop (by decide) 0x303c 2
    (op303a p3.wide).step (op303a p3.wide).writes rfl rfl rfl
  obtain ⟨t1,p1⟩ := p2.pop (by decide) 0x303e 2
    (op303c p2.wide).step (op303c p2.wide).writes rfl rfl rfl
  obtain ⟨t0,p0⟩ := p1.pop (by decide) 0x303f 1
    (op303e p1.wide).step (op303e p1.wide).writes rfl rfl rfl
  exact p0.leave rfl rfl

theorem at2f67 [StackModel σ] (h : Binary.Site code s 0x2f67)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x2f68 (gpr s 0) :=
  h.pushReg w 0x2f68 0 1 (op2f67 h.wide).step (op2f67 h.wide).writes rfl rfl rfl

omit [DataModel σ] in
theorem at2f68 (h : Cursor code a s 0x2f68) :
    ∃ t, Cursor code a t 0x2f6b ∧ gpr t = setReg (gpr s) 15 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f6b (op2f68 h.wide).step (op2f68 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2f6b (h : Cursor code a s 0x2f6b) :
    ∃ t, Cursor code a t 0x2f6e ∧ gpr t = setReg (gpr s) 14 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f6e (op2f6b h.wide).step (op2f6b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2f6e (h : Cursor code a s 0x2f6e) :
    ∃ t, Cursor code a t 0x2f71 ∧ gpr t = setReg (gpr s) 3 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f71 (op2f6e h.wide).step (op2f6e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2f71 (h : Cursor code a s 0x2f71) :
    ∃ t, Cursor code a t 0x2f78 ∧ gpr t = setReg (gpr s) 6 (0x1000275be) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f78 (op2f71 h.wide).step (op2f71 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2f78 (h : Cursor code a s 0x2f78) :
    ∃ t, Cursor code a t 0x2f7d ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f7d (op2f78 h.wide).step (op2f78 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2f7d [StackModel σ] (h : Binary.Site code s 0x2f7d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x2a1a (pcAt 0x2f82) :=
  h.direct w 0x2a1a 0x2f82 0xfffffa98 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2f82 (h : Cursor code a s 0x2f82) :
    ∃ t, Cursor code a t 0x2f84 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f84 (op2f82 h.wide).step (op2f82 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at2f84 (h : Cursor code a s 0x2f84) :
    ∃ t, Cursor code a t (if cond s 4 then 0x302f else 0x2f8a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x302f else 0x2f8a)
    (op2f84 h.wide).step (op2f84 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x302f else pcAt 0x2f8a) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2f8a (h : Cursor code a s 0x2f8a) :
    ∃ t, Cursor code a t 0x2f8d ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 15 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f8d (op2f8a h.wide).step (op2f8a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 15 &&& dword s 15) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at2f8d (h : Cursor code a s 0x2f8d) :
    ∃ t, Cursor code a t (if cond s 4 then 0x3019 else 0x2f93) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x3019 else 0x2f93)
    (op2f8d h.wide).step (op2f8d h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x3019 else pcAt 0x2f93) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2f93 (h : Cursor code a s 0x2f93) :
    ∃ t, Cursor code a t 0x2f96 ∧ gpr t = setReg (gpr s) 12 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f96 (op2f93 h.wide).step (op2f93 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2f96 (h : Cursor code a s 0x2f96) :
    ∃ t, Cursor code a t 0x2f99 ∧ gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2f99 (op2f96 h.wide).step (op2f96 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2f99 (h : Cursor code a s 0x2f99) :
    ∃ t, Cursor code a t 0x2fa0 ∧ gpr t = setReg (gpr s) 13 (0x1000291d0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fa0 (op2f99 h.wide).step (op2f99 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

theorem at2fa0 (h : Cursor code a s 0x2fa0)
    (rd : DataReadable s (gpr s 14 + (gpr s 15 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, Cursor code a t 0x2fa5 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 14 + (gpr s 15 <<< (0 : Nat)) + 0x0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fa5 (op2fa0 h.wide).step (op2fa0 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at2fa5 (h : Binary.Site code s 0x2fa5) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd7) 1) :
    ∃ t, PutBlock s t 0x2fa8 (gpr s 5 + 0xffffffffffffffd7) (octet s 0) := by
  refine putBlock (n := 8) h 0x2fa8 w (octet s 0)
    (op2fa5 h.wide).step (op2fa5 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2fa5,ToolsArgs.certifyAt,movM8R8Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2fa5,ToolsArgs.certifyAt,movM8R8Effect]) rfl

omit [DataModel σ] in
theorem at2fa8 (h : Cursor code a s 0x2fa8) :
    ∃ t, Cursor code a t 0x2fac ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((gpr s 0).toNat ≤ 0x1f) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fac (op2fa8 h.wide).step (op2fa8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0x1f) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem at2fac (h : Cursor code a s 0x2fac) :
    ∃ t, Cursor code a t (if cond s 7 then 0x2fd9 else 0x2fae) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 7 then 0x2fd9 else 0x2fae)
    (op2fac h.wide).step (op2fac h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2fd9 else pcAt 0x2fae) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2fae (h : Binary.Site code s 0x2fae) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd1) 4) :
    ∃ t, PutBlock s t 0x2fb5 (gpr s 5 + 0xffffffffffffffd1) (0x3030755c#32) := by
  refine putBlock (n := 32) h 0x2fb5 w (0x3030755c#32)
    (op2fae h.wide).step (op2fae h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2fae,ToolsArgs.certifyAt,movM32Imm32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2fae,ToolsArgs.certifyAt,movM32Imm32Effect]) rfl

omit [DataModel σ] in
theorem at2fb5 (h : Cursor code a s 0x2fb5) :
    ∃ t, Cursor code a t 0x2fb7 ∧ gpr t = setReg (gpr s) 1 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fb7 (op2fb5 h.wide).step (op2fb5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2fb7 (h : Cursor code a s 0x2fb7) :
    ∃ t, Cursor code a t 0x2fba ∧ gpr t = setReg (gpr s) 1 ((dword s 1 >>> (0x4 : Nat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fba (op2fb7 h.wide).step (op2fb7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at2fba (h : Cursor code a s 0x2fba)
    (rd : DataReadable s (gpr s 1 + (gpr s 13 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, Cursor code a t 0x2fbe ∧ gpr t = setReg (gpr s) 1 (mergeGPR 8 (memLoad s.external (gpr s 1 + (gpr s 13 <<< (0 : Nat)) + 0x0) 8) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fbe (op2fba h.wide).step (op2fba h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at2fbe (h : Binary.Site code s 0x2fbe) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd5) 1) :
    ∃ t, PutBlock s t 0x2fc1 (gpr s 5 + 0xffffffffffffffd5) (octet s 1) := by
  refine putBlock (n := 8) h 0x2fc1 w (octet s 1)
    (op2fbe h.wide).step (op2fbe h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2fbe,ToolsArgs.certifyAt,movM8R8Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2fbe,ToolsArgs.certifyAt,movM8R8Effect]) rfl

omit [DataModel σ] in
theorem at2fc1 (h : Cursor code a s 0x2fc1) :
    ∃ t, Cursor code a t 0x2fc4 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 &&& 0xf).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fc4 (op2fc1 h.wide).step (op2fc1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at2fc4 (h : Cursor code a s 0x2fc4)
    (rd : DataReadable s (gpr s 0 + (gpr s 13 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, Cursor code a t 0x2fc8 ∧ gpr t = setReg (gpr s) 0 (mergeGPR 8 (memLoad s.external (gpr s 0 + (gpr s 13 <<< (0 : Nat)) + 0x0) 8) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fc8 (op2fc4 h.wide).step (op2fc4 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at2fc8 (h : Binary.Site code s 0x2fc8) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd6) 1) :
    ∃ t, PutBlock s t 0x2fcb (gpr s 5 + 0xffffffffffffffd6) (octet s 0) := by
  refine putBlock (n := 8) h 0x2fcb w (octet s 0)
    (op2fc8 h.wide).step (op2fc8 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2fc8,ToolsArgs.certifyAt,movM8R8Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2fc8,ToolsArgs.certifyAt,movM8R8Effect]) rfl

omit [DataModel σ] in
theorem at2fcb (h : Cursor code a s 0x2fcb) :
    ∃ t, Cursor code a t 0x2fce ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fce (op2fcb h.wide).step (op2fcb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2fce (h : Cursor code a s 0x2fce) :
    ∃ t, Cursor code a t 0x2fd2 ∧ gpr t = setReg (gpr s) 6 ((gpr s 5 + 0xffffffffffffffd1)) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fd2 (op2fce h.wide).step (op2fce h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2fd2 (h : Cursor code a s 0x2fd2) :
    ∃ t, Cursor code a t 0x2fd7 ∧ gpr t = setReg (gpr s) 2 (0x6) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fd7 (op2fd2 h.wide).step (op2fd2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2fd7 [StackModel σ] (h : Cursor code a s 0x2fd7) :
    ∃ t, Cursor code a t 0x3008 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x3008 (op2fd7 h.wide).step (op2fd7 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2fd9 (h : Cursor code a s 0x2fd9) :
    ∃ t, Cursor code a t 0x2fdd ∧
      gpr t = gpr s ∧ cond t 4 = (gpr s 0 == 0x5c) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fdd (op2fd9 h.wide).step (op2fd9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0x5c) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at2fdd (h : Cursor code a s 0x2fdd) :
    ∃ t, Cursor code a t (if cond s 4 then 0x2fe4 else 0x2fdf) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x2fe4 else 0x2fdf)
    (op2fdd h.wide).step (op2fdd h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2fe4 else pcAt 0x2fdf) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2fdf (h : Cursor code a s 0x2fdf) :
    ∃ t, Cursor code a t 0x2fe2 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0x22) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fe2 (op2fdf h.wide).step (op2fdf h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (0x22) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at2fe2 (h : Cursor code a s 0x2fe2) :
    ∃ t, Cursor code a t (if cond s 5 then 0x2ffc else 0x2fe4) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x2ffc else 0x2fe4)
    (op2fe2 h.wide).step (op2fe2 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2ffc else pcAt 0x2fe4) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2fe4 (h : Cursor code a s 0x2fe4) :
    ∃ t, Cursor code a t 0x2fe7 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fe7 (op2fe4 h.wide).step (op2fe4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2fe7 (h : Cursor code a s 0x2fe7) :
    ∃ t, Cursor code a t 0x2fee ∧ gpr t = setReg (gpr s) 6 (0x100027210) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fee (op2fe7 h.wide).step (op2fe7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2fee (h : Cursor code a s 0x2fee) :
    ∃ t, Cursor code a t 0x2ff3 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0x2ff3 (op2fee h.wide).step (op2fee h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2ff3 [StackModel σ] (h : Binary.Site code s 0x2ff3)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x2a1a (pcAt 0x2ff8) :=
  h.direct w 0x2a1a 0x2ff8 0xfffffa22 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2ff8 (h : Cursor code a s 0x2ff8) :
    ∃ t, Cursor code a t 0x2ffa ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2ffa (op2ff8 h.wide).step (op2ff8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at2ffa (h : Cursor code a s 0x2ffa) :
    ∃ t, Cursor code a t (if cond s 4 then 0x302f else 0x2ffc) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x302f else 0x2ffc)
    (op2ffa h.wide).step (op2ffa h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x302f else pcAt 0x2ffc) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2ffc (h : Cursor code a s 0x2ffc) :
    ∃ t, Cursor code a t 0x2fff ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := exec h 0x2fff (op2ffc h.wide).step (op2ffc h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2fff (h : Cursor code a s 0x2fff) :
    ∃ t, Cursor code a t 0x3003 ∧ gpr t = setReg (gpr s) 6 ((gpr s 5 + 0xffffffffffffffd7)) := by
  obtain ⟨t,go,e⟩ := exec h 0x3003 (op2fff h.wide).step (op2fff h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at3003 (h : Cursor code a s 0x3003) :
    ∃ t, Cursor code a t 0x3008 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0x3008 (op3003 h.wide).step (op3003 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at3008 [StackModel σ] (h : Binary.Site code s 0x3008)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x2a1a (pcAt 0x300d) :=
  h.direct w 0x2a1a 0x300d 0xfffffa0d rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at300d (h : Cursor code a s 0x300d) :
    ∃ t, Cursor code a t 0x300f ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x300f (op300d h.wide).step (op300d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at300f (h : Cursor code a s 0x300f) :
    ∃ t, Cursor code a t (if cond s 4 then 0x302f else 0x3011) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x302f else 0x3011)
    (op300f h.wide).step (op300f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x302f else pcAt 0x3011) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at3011 (h : Cursor code a s 0x3011) :
    ∃ t, Cursor code a t 0x3014 ∧ gpr t = setReg (gpr s) 15 (gpr s 15 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x3014 (op3011 h.wide).step (op3011 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at3014 (h : Cursor code a s 0x3014) :
    ∃ t, Cursor code a t 0x3017 ∧
      gpr t = gpr s ∧ cond t 5 = !(gpr s 12 == gpr s 15) := by
  obtain ⟨t,go,e⟩ := exec h 0x3017 (op3014 h.wide).step (op3014 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 12) (gpr s 15) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at3017 (h : Cursor code a s 0x3017) :
    ∃ t, Cursor code a t (if cond s 5 then 0x2fa0 else 0x3019) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x2fa0 else 0x3019)
    (op3017 h.wide).step (op3017 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2fa0 else pcAt 0x3019) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at3019 (h : Cursor code a s 0x3019) :
    ∃ t, Cursor code a t 0x3020 ∧ gpr t = setReg (gpr s) 6 (0x1000275be) := by
  obtain ⟨t,go,e⟩ := exec h 0x3020 (op3019 h.wide).step (op3019 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at3020 (h : Cursor code a s 0x3020) :
    ∃ t, Cursor code a t 0x3023 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := exec h 0x3023 (op3020 h.wide).step (op3020 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at3023 (h : Cursor code a s 0x3023) :
    ∃ t, Cursor code a t 0x3028 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0x3028 (op3023 h.wide).step (op3023 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at3028 [StackModel σ] (h : Binary.Site code s 0x3028)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x2a1a (pcAt 0x302d) :=
  h.direct w 0x2a1a 0x302d 0xfffff9ed rfl rfl rfl rfl (by decide)

theorem at302d [StackModel σ] (h : Cursor code a s 0x302d) :
    ∃ t, Cursor code a t 0x3031 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x3031 (op302d h.wide).step (op302d h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at302f (h : Cursor code a s 0x302f) :
    ∃ t, Cursor code a t 0x3031 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x3031 (op302f h.wide).step (op302f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at3031 (h : Cursor code a s 0x3031) :
    ∃ t, Cursor code a t 0x3035 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 + 0x8) := by
  obtain ⟨t,go,e⟩ := exec h 0x3035 (op3031 h.wide).step (op3031 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 4) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
