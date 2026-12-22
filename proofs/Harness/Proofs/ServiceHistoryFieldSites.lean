import Harness.Proofs.ServiceHistoryFrame

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

open Ops

def code : Region := ⟨0x2a5b, [
  0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,0x50,0x89,0xd3,
  0x41,0x89,0xf7,0x49,0x89,0xfc,0x48,0x8d,0x35,0x46,0x4b,0x2,0x0,0xba,0x1,0x0,
  0x0,0x0,0xe8,0x98,0xff,0xff,0xff,0x45,0x31,0xf6,0x85,0xc0,0xf,0x84,0x28,0x1,
  0x0,0x0,0x41,0x8b,0x44,0x24,0x8,0x85,0xc0,0xf,0x84,0x1b,0x1,0x0,0x0,0x45,
  0x31,0xed,0x45,0x31,0xf6,0x49,0x8b,0xc,0x24,0x48,0x8d,0x51,0x1,0x49,0x89,0x14,
  0x24,0x8a,0x9,0xff,0xc8,0x41,0x89,0x44,0x24,0x8,0x80,0xf9,0x22,0xf,0x84,0xed,
  0x0,0x0,0x0,0x80,0xf9,0x20,0xf,0x82,0xee,0x0,0x0,0x0,0x41,0xff,0xc5,0x45,
  0x39,0xfd,0xf,0x87,0xe2,0x0,0x0,0x0,0x80,0xf9,0x5c,0x75,0x30,0x4c,0x89,0xe7,
  0x48,0x8d,0x35,0x2e,0x47,0x2,0x0,0xba,0x1,0x0,0x0,0x0,0xe8,0x2e,0xff,0xff,
  0xff,0x85,0xc0,0x75,0x18,0x4c,0x89,0xe7,0x48,0x8d,0x35,0xc4,0x4a,0x2,0x0,0xba,
  0x1,0x0,0x0,0x0,0xe8,0x16,0xff,0xff,0xff,0x85,0xc0,0x74,0xe,0x41,0x8b,0x44,
  0x24,0x8,0x85,0xc0,0x75,0x8f,0xe9,0x9f,0x0,0x0,0x0,0x4c,0x89,0xe7,0x48,0x8d,
  0x35,0xd,0x47,0x2,0x0,0xba,0x3,0x0,0x0,0x0,0xe8,0xf0,0xfe,0xff,0xff,0x85,
  0xc0,0xf,0x84,0x83,0x0,0x0,0x0,0x41,0x8b,0x44,0x24,0x8,0x83,0xf8,0x2,0x72,
  0x79,0x49,0x8b,0xc,0x24,0xf,0xb6,0x11,0x8d,0x72,0xd0,0x40,0x80,0xfe,0x9,0x77,
  0x5,0x83,0xc2,0xd0,0xeb,0x13,0x8d,0x72,0x9f,0x40,0x80,0xfe,0x6,0x72,0x7,0xba,
  0xff,0xff,0xff,0xff,0xeb,0x3,0x83,0xc2,0xa9,0xf,0xb6,0x71,0x1,0x8d,0x7e,0xd0,
  0x40,0x80,0xff,0x9,0x77,0x5,0x83,0xc6,0xd0,0xeb,0x13,0x8d,0x7e,0x9f,0x40,0x80,
  0xff,0x6,0x72,0x7,0xbe,0xff,0xff,0xff,0xff,0xeb,0x3,0x83,0xc6,0xa9,0x83,0xfa,
  0x1,0x77,0x27,0x85,0xf6,0x78,0x23,0x9,0xd6,0x74,0x1f,0x48,0x83,0xc1,0x2,0x49,
  0x89,0xc,0x24,0x83,0xc0,0xfe,0x41,0x89,0x44,0x24,0x8,0xe9,0x62,0xff,0xff,0xff,
  0x45,0x31,0xf6,0x41,0x9,0xdd,0x41,0xf,0x95,0xc6,0x44,0x89,0xf0,0x48,0x83,0xc4,
  0x8,0x5b,0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]⟩

theorem found : code.found image := sectionAt (by decide +kernel)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

theorem restore [StackModel σ] {rax rdx : Word}
    (p6 : Exit code s t 0x2bbc true 6 m rax rdx) :
    ∃ u, Back s u rax rdx ∧ u.external = m := by
  obtain ⟨t5,p5⟩ := p6.pop (by decide) 0x2bbd 1
    (op2bbc p6.wide).step (op2bbc p6.wide).writes rfl rfl rfl
  obtain ⟨t4,p4⟩ := p5.pop (by decide) 0x2bbf 2
    (op2bbd p5.wide).step (op2bbd p5.wide).writes rfl rfl rfl
  obtain ⟨t3,p3⟩ := p4.pop (by decide) 0x2bc1 2
    (op2bbf p4.wide).step (op2bbf p4.wide).writes rfl rfl rfl
  obtain ⟨t2,p2⟩ := p3.pop (by decide) 0x2bc3 2
    (op2bc1 p3.wide).step (op2bc1 p3.wide).writes rfl rfl rfl
  obtain ⟨t1,p1⟩ := p2.pop (by decide) 0x2bc5 2
    (op2bc3 p2.wide).step (op2bc3 p2.wide).writes rfl rfl rfl
  obtain ⟨t0,p0⟩ := p1.pop (by decide) 0x2bc6 1
    (op2bc5 p1.wide).step (op2bc5 p1.wide).writes rfl rfl rfl
  exact p0.leave rfl rfl

theorem at2a8d (h : Cursor code a s 0x2a8d)
    (rd : DataReadable s (gpr s 12 + 0x8) 4) :
    ∃ t, Cursor code a t 0x2a92 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 12 + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2a92 (op2a8d h.wide).step (op2a8d h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2a92 (h : Cursor code a s 0x2a92) :
    ∃ t, Cursor code a t 0x2a94 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2a94 (op2a92 h.wide).step (op2a92 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at2a94 (h : Cursor code a s 0x2a94) :
    ∃ t, Cursor code a t (if cond s 4 then 0x2bb5 else 0x2a9a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x2bb5 else 0x2a9a)
    (op2a94 h.wide).step (op2a94 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2bb5 else pcAt 0x2a9a) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2a9a (h : Cursor code a s 0x2a9a) :
    ∃ t, Cursor code a t 0x2a9d ∧ gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2a9d (op2a9a h.wide).step (op2a9a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2a9d (h : Cursor code a s 0x2a9d) :
    ∃ t, Cursor code a t 0x2aa0 ∧ gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2aa0 (op2a9d h.wide).step (op2a9d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

theorem at2aa0 (h : Cursor code a s 0x2aa0)
    (rd : DataReadable s (gpr s 12 + 0x0) 8) :
    ∃ t, Cursor code a t 0x2aa4 ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 12 + 0x0) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2aa4 (op2aa0 h.wide).step (op2aa0 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2aa4 (h : Cursor code a s 0x2aa4) :
    ∃ t, Cursor code a t 0x2aa8 ∧ gpr t = setReg (gpr s) 2 ((gpr s 1 + 0x1)) := by
  obtain ⟨t,go,e⟩ := exec h 0x2aa8 (op2aa4 h.wide).step (op2aa4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2aa8 (h : Binary.Site code s 0x2aa8) (w : DataWritable s (gpr s 12 + 0x0) 8) :
    ∃ t, PutBlock s t 0x2aac (gpr s 12 + 0x0) (gpr s 2) := by
  refine putBlock (n := 64) h 0x2aac w (gpr s 2)
    (op2aa8 h.wide).step (op2aa8 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2aa8,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2aa8,ToolsArgs.certifyAt]) rfl

theorem at2aac (h : Cursor code a s 0x2aac)
    (rd : DataReadable s (gpr s 1 + 0x0) 1) :
    ∃ t, Cursor code a t 0x2aae ∧ gpr t = setReg (gpr s) 1 (mergeGPR 8 (memLoad s.external (gpr s 1 + 0x0) 8) (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := exec h 0x2aae (op2aac h.wide).step (op2aac h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2aae (h : Cursor code a s 0x2aae) :
    ∃ t, Cursor code a t 0x2ab0 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 - 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2ab0 (op2aae h.wide).step (op2aae h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at2ab0 (h : Binary.Site code s 0x2ab0) (w : DataWritable s (gpr s 12 + 0x8) 4) :
    ∃ t, PutBlock s t 0x2ab5 (gpr s 12 + 0x8) (dword s 0) := by
  refine putBlock (n := 32) h 0x2ab5 w (dword s 0)
    (op2ab0 h.wide).step (op2ab0 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2ab0,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2ab0,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2ab5 (h : Cursor code a s 0x2ab5) :
    ∃ t, Cursor code a t 0x2ab8 ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 1 == 0x22) := by
  obtain ⟨t,go,e⟩ := exec h 0x2ab8 (op2ab5 h.wide).step (op2ab5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) (0x22) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at2ab8 (h : Cursor code a s 0x2ab8) :
    ∃ t, Cursor code a t (if cond s 4 then 0x2bab else 0x2abe) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x2bab else 0x2abe)
    (op2ab8 h.wide).step (op2ab8 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2bab else pcAt 0x2abe) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2abe (h : Cursor code a s 0x2abe) :
    ∃ t, Cursor code a t 0x2ac1 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 1).toNat < 0x20) := by
  obtain ⟨t,go,e⟩ := exec h 0x2ac1 (op2abe h.wide).step (op2abe h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) (0x20) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at2ac1 (h : Cursor code a s 0x2ac1) :
    ∃ t, Cursor code a t (if cond s 2 then 0x2bb5 else 0x2ac7) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x2bb5 else 0x2ac7)
    (op2ac1 h.wide).step (op2ac1 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2bb5 else pcAt 0x2ac7) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2ac7 (h : Cursor code a s 0x2ac7) :
    ∃ t, Cursor code a t 0x2aca ∧ gpr t = setReg (gpr s) 13 ((dword s 13 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2aca (op2ac7 h.wide).step (op2ac7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2aca (h : Cursor code a s 0x2aca) :
    ∃ t, Cursor code a t 0x2acd ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((dword s 13).toNat ≤ (dword s 15).toNat) := by
  obtain ⟨t,go,e⟩ := exec h 0x2acd (op2aca h.wide).step (op2aca h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) (dword s 15) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

theorem at2acd (h : Cursor code a s 0x2acd) :
    ∃ t, Cursor code a t (if cond s 7 then 0x2bb5 else 0x2ad3) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 7 then 0x2bb5 else 0x2ad3)
    (op2acd h.wide).step (op2acd h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2bb5 else pcAt 0x2ad3) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2ad3 (h : Cursor code a s 0x2ad3) :
    ∃ t, Cursor code a t 0x2ad6 ∧
      gpr t = gpr s ∧ cond t 5 = !(octet s 1 == 0x5c) := by
  obtain ⟨t,go,e⟩ := exec h 0x2ad6 (op2ad3 h.wide).step (op2ad3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 1) (0x5c) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at2ad6 (h : Cursor code a s 0x2ad6) :
    ∃ t, Cursor code a t (if cond s 5 then 0x2b08 else 0x2ad8) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x2b08 else 0x2ad8)
    (op2ad6 h.wide).step (op2ad6 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2b08 else pcAt 0x2ad8) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2ad8 (h : Cursor code a s 0x2ad8) :
    ∃ t, Cursor code a t 0x2adb ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := exec h 0x2adb (op2ad8 h.wide).step (op2ad8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2adb (h : Cursor code a s 0x2adb) :
    ∃ t, Cursor code a t 0x2ae2 ∧ gpr t = setReg (gpr s) 6 (0x100027210) := by
  obtain ⟨t,go,e⟩ := exec h 0x2ae2 (op2adb h.wide).step (op2adb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2ae2 (h : Cursor code a s 0x2ae2) :
    ∃ t, Cursor code a t 0x2ae7 ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0x2ae7 (op2ae2 h.wide).step (op2ae2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2ae7 [StackModel σ] (h : Binary.Site code s 0x2ae7)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x2a1a (pcAt 0x2aec) :=
  h.direct w 0x2a1a 0x2aec 0xffffff2e rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2aec (h : Cursor code a s 0x2aec) :
    ∃ t, Cursor code a t 0x2aee ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2aee (op2aec h.wide).step (op2aec h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at2aee (h : Cursor code a s 0x2aee) :
    ∃ t, Cursor code a t (if cond s 5 then 0x2b08 else 0x2af0) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x2b08 else 0x2af0)
    (op2aee h.wide).step (op2aee h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2b08 else pcAt 0x2af0) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2af0 (h : Cursor code a s 0x2af0) :
    ∃ t, Cursor code a t 0x2af3 ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := exec h 0x2af3 (op2af0 h.wide).step (op2af0 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2af3 (h : Cursor code a s 0x2af3) :
    ∃ t, Cursor code a t 0x2afa ∧ gpr t = setReg (gpr s) 6 (0x1000275be) := by
  obtain ⟨t,go,e⟩ := exec h 0x2afa (op2af3 h.wide).step (op2af3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2afa (h : Cursor code a s 0x2afa) :
    ∃ t, Cursor code a t 0x2aff ∧ gpr t = setReg (gpr s) 2 (0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0x2aff (op2afa h.wide).step (op2afa h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2aff [StackModel σ] (h : Binary.Site code s 0x2aff)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x2a1a (pcAt 0x2b04) :=
  h.direct w 0x2a1a 0x2b04 0xffffff16 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2b04 (h : Cursor code a s 0x2b04) :
    ∃ t, Cursor code a t 0x2b06 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b06 (op2b04 h.wide).step (op2b04 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at2b06 (h : Cursor code a s 0x2b06) :
    ∃ t, Cursor code a t (if cond s 4 then 0x2b16 else 0x2b08) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x2b16 else 0x2b08)
    (op2b06 h.wide).step (op2b06 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2b16 else pcAt 0x2b08) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2b08 (h : Cursor code a s 0x2b08)
    (rd : DataReadable s (gpr s 12 + 0x8) 4) :
    ∃ t, Cursor code a t 0x2b0d ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 12 + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b0d (op2b08 h.wide).step (op2b08 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b0d (h : Cursor code a s 0x2b0d) :
    ∃ t, Cursor code a t 0x2b0f ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b0f (op2b0d h.wide).step (op2b0d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at2b0f (h : Cursor code a s 0x2b0f) :
    ∃ t, Cursor code a t (if cond s 5 then 0x2aa0 else 0x2b11) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x2aa0 else 0x2b11)
    (op2b0f h.wide).step (op2b0f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2aa0 else pcAt 0x2b11) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2b11 [StackModel σ] (h : Cursor code a s 0x2b11) :
    ∃ t, Cursor code a t 0x2bb5 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x2bb5 (op2b11 h.wide).step (op2b11 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b16 (h : Cursor code a s 0x2b16) :
    ∃ t, Cursor code a t 0x2b19 ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b19 (op2b16 h.wide).step (op2b16 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b19 (h : Cursor code a s 0x2b19) :
    ∃ t, Cursor code a t 0x2b20 ∧ gpr t = setReg (gpr s) 6 (0x10002722d) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b20 (op2b19 h.wide).step (op2b19 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b20 (h : Cursor code a s 0x2b20) :
    ∃ t, Cursor code a t 0x2b25 ∧ gpr t = setReg (gpr s) 2 (0x3) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b25 (op2b20 h.wide).step (op2b20 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2b25 [StackModel σ] (h : Binary.Site code s 0x2b25)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, Pushed s t 0x2a1a (pcAt 0x2b2a) :=
  h.direct w 0x2a1a 0x2b2a 0xfffffef0 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2b2a (h : Cursor code a s 0x2b2a) :
    ∃ t, Cursor code a t 0x2b2c ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b2c (op2b2a h.wide).step (op2b2a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at2b2c (h : Cursor code a s 0x2b2c) :
    ∃ t, Cursor code a t (if cond s 4 then 0x2bb5 else 0x2b32) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x2bb5 else 0x2b32)
    (op2b2c h.wide).step (op2b2c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2bb5 else pcAt 0x2b32) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2b32 (h : Cursor code a s 0x2b32)
    (rd : DataReadable s (gpr s 12 + 0x8) 4) :
    ∃ t, Cursor code a t 0x2b37 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 12 + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b37 (op2b32 h.wide).step (op2b32 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b37 (h : Cursor code a s 0x2b37) :
    ∃ t, Cursor code a t 0x2b3a ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 0).toNat < 0x2) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b3a (op2b37 h.wide).step (op2b37 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (0x2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at2b3a (h : Cursor code a s 0x2b3a) :
    ∃ t, Cursor code a t (if cond s 2 then 0x2bb5 else 0x2b3c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x2bb5 else 0x2b3c)
    (op2b3a h.wide).step (op2b3a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2bb5 else pcAt 0x2b3c) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2b3c (h : Cursor code a s 0x2b3c)
    (rd : DataReadable s (gpr s 12 + 0x0) 8) :
    ∃ t, Cursor code a t 0x2b40 ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 12 + 0x0) 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b40 (op2b3c h.wide).step (op2b3c h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at2b40 (h : Cursor code a s 0x2b40)
    (rd : DataReadable s (gpr s 1 + 0x0) 1) :
    ∃ t, Cursor code a t 0x2b43 ∧ gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 1 + 0x0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b43 (op2b40 h.wide).step (op2b40 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b43 (h : Cursor code a s 0x2b43) :
    ∃ t, Cursor code a t 0x2b46 ∧ gpr t = setReg (gpr s) 6 (((gpr s 2 + 0xffffffffffffffd0).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b46 (op2b43 h.wide).step (op2b43 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b46 (h : Cursor code a s 0x2b46) :
    ∃ t, Cursor code a t 0x2b4a ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((octet s 6).toNat ≤ 0x9) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b4a (op2b46 h.wide).step (op2b46 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) (0x9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem at2b4a (h : Cursor code a s 0x2b4a) :
    ∃ t, Cursor code a t (if cond s 7 then 0x2b51 else 0x2b4c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 7 then 0x2b51 else 0x2b4c)
    (op2b4a h.wide).step (op2b4a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2b51 else pcAt 0x2b4c) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b4c (h : Cursor code a s 0x2b4c) :
    ∃ t, Cursor code a t 0x2b4f ∧ gpr t = setReg (gpr s) 2 ((dword s 2 + 0xffffffd0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b4f (op2b4c h.wide).step (op2b4c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at2b4f [StackModel σ] (h : Cursor code a s 0x2b4f) :
    ∃ t, Cursor code a t 0x2b64 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x2b64 (op2b4f h.wide).step (op2b4f h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b51 (h : Cursor code a s 0x2b51) :
    ∃ t, Cursor code a t 0x2b54 ∧ gpr t = setReg (gpr s) 6 (((gpr s 2 + 0xffffffffffffff9f).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b54 (op2b51 h.wide).step (op2b51 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b54 (h : Cursor code a s 0x2b54) :
    ∃ t, Cursor code a t 0x2b58 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 6).toNat < 0x6) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b58 (op2b54 h.wide).step (op2b54 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) (0x6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at2b58 (h : Cursor code a s 0x2b58) :
    ∃ t, Cursor code a t (if cond s 2 then 0x2b61 else 0x2b5a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x2b61 else 0x2b5a)
    (op2b58 h.wide).step (op2b58 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2b61 else pcAt 0x2b5a) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b5a (h : Cursor code a s 0x2b5a) :
    ∃ t, Cursor code a t 0x2b5f ∧ gpr t = setReg (gpr s) 2 (0xffffffff) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b5f (op2b5a h.wide).step (op2b5a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at2b5f [StackModel σ] (h : Cursor code a s 0x2b5f) :
    ∃ t, Cursor code a t 0x2b64 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x2b64 (op2b5f h.wide).step (op2b5f h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b61 (h : Cursor code a s 0x2b61) :
    ∃ t, Cursor code a t 0x2b64 ∧ gpr t = setReg (gpr s) 2 ((dword s 2 + 0xffffffa9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b64 (op2b61 h.wide).step (op2b61 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at2b64 (h : Cursor code a s 0x2b64)
    (rd : DataReadable s (gpr s 1 + 0x1) 1) :
    ∃ t, Cursor code a t 0x2b68 ∧ gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 1 + 0x1) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b68 (op2b64 h.wide).step (op2b64 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b68 (h : Cursor code a s 0x2b68) :
    ∃ t, Cursor code a t 0x2b6b ∧ gpr t = setReg (gpr s) 7 (((gpr s 6 + 0xffffffffffffffd0).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b6b (op2b68 h.wide).step (op2b68 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b6b (h : Cursor code a s 0x2b6b) :
    ∃ t, Cursor code a t 0x2b6f ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((octet s 7).toNat ≤ 0x9) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b6f (op2b6b h.wide).step (op2b6b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 7) (0x9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem at2b6f (h : Cursor code a s 0x2b6f) :
    ∃ t, Cursor code a t (if cond s 7 then 0x2b76 else 0x2b71) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 7 then 0x2b76 else 0x2b71)
    (op2b6f h.wide).step (op2b6f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2b76 else pcAt 0x2b71) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b71 (h : Cursor code a s 0x2b71) :
    ∃ t, Cursor code a t 0x2b74 ∧ gpr t = setReg (gpr s) 6 ((dword s 6 + 0xffffffd0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b74 (op2b71 h.wide).step (op2b71 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem at2b74 [StackModel σ] (h : Cursor code a s 0x2b74) :
    ∃ t, Cursor code a t 0x2b89 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x2b89 (op2b74 h.wide).step (op2b74 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b76 (h : Cursor code a s 0x2b76) :
    ∃ t, Cursor code a t 0x2b79 ∧ gpr t = setReg (gpr s) 7 (((gpr s 6 + 0xffffffffffffff9f).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b79 (op2b76 h.wide).step (op2b76 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b79 (h : Cursor code a s 0x2b79) :
    ∃ t, Cursor code a t 0x2b7d ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 7).toNat < 0x6) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b7d (op2b79 h.wide).step (op2b79 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 7) (0x6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at2b7d (h : Cursor code a s 0x2b7d) :
    ∃ t, Cursor code a t (if cond s 2 then 0x2b86 else 0x2b7f) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 2 then 0x2b86 else 0x2b7f)
    (op2b7d h.wide).step (op2b7d h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2b86 else pcAt 0x2b7f) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b7f (h : Cursor code a s 0x2b7f) :
    ∃ t, Cursor code a t 0x2b84 ∧ gpr t = setReg (gpr s) 6 (0xffffffff) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b84 (op2b7f h.wide).step (op2b7f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at2b84 [StackModel σ] (h : Cursor code a s 0x2b84) :
    ∃ t, Cursor code a t 0x2b89 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x2b89 (op2b84 h.wide).step (op2b84 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b86 (h : Cursor code a s 0x2b86) :
    ∃ t, Cursor code a t 0x2b89 ∧ gpr t = setReg (gpr s) 6 ((dword s 6 + 0xffffffa9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b89 (op2b86 h.wide).step (op2b86 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2b89 (h : Cursor code a s 0x2b89) :
    ∃ t, Cursor code a t 0x2b8c ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((dword s 2).toNat ≤ 0x1) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b8c (op2b89 h.wide).step (op2b89 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (0x1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem at2b8c (h : Cursor code a s 0x2b8c) :
    ∃ t, Cursor code a t (if cond s 7 then 0x2bb5 else 0x2b8e) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 7 then 0x2bb5 else 0x2b8e)
    (op2b8c h.wide).step (op2b8c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2bb5 else pcAt 0x2b8e) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b8e (h : Cursor code a s 0x2b8e) :
    ∃ t, Cursor code a t 0x2b90 ∧
      gpr t = gpr s ∧ cond t 8 = (dword s 6).msb := by
  obtain ⟨t,go,e⟩ := exec h 0x2b90 (op2b8e h.wide).step (op2b8e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).SF = (dword s 6 &&& dword s 6).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,f,BitVec.and_self]

theorem at2b90 (h : Cursor code a s 0x2b90) :
    ∃ t, Cursor code a t (if cond s 8 then 0x2bb5 else 0x2b92) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 8 then 0x2bb5 else 0x2b92)
    (op2b90 h.wide).step (op2b90 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 8 then pcAt 0x2bb5 else pcAt 0x2b92) = _; cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b92 (h : Cursor code a s 0x2b92) :
    ∃ t, Cursor code a t 0x2b94 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 ||| dword s 2).setWidth 64) ∧ cond t 4 = ((dword s 6 ||| dword s 2) == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b94 (op2b92 h.wide).step (op2b92 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 6 ||| dword s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f]

theorem at2b94 (h : Cursor code a s 0x2b94) :
    ∃ t, Cursor code a t (if cond s 4 then 0x2bb5 else 0x2b96) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x2bb5 else 0x2b96)
    (op2b94 h.wide).step (op2b94 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2bb5 else pcAt 0x2b96) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2b96 (h : Cursor code a s 0x2b96) :
    ∃ t, Cursor code a t 0x2b9a ∧ gpr t = setReg (gpr s) 1 (gpr s 1 + 0x2) := by
  obtain ⟨t,go,e⟩ := exec h 0x2b9a (op2b96 h.wide).step (op2b96 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem at2b9a (h : Binary.Site code s 0x2b9a) (w : DataWritable s (gpr s 12 + 0x0) 8) :
    ∃ t, PutBlock s t 0x2b9e (gpr s 12 + 0x0) (gpr s 1) := by
  refine putBlock (n := 64) h 0x2b9e w (gpr s 1)
    (op2b9a h.wide).step (op2b9a h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2b9a,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2b9a,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2b9e (h : Cursor code a s 0x2b9e) :
    ∃ t, Cursor code a t 0x2ba1 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 + 0xfffffffe).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2ba1 (op2b9e h.wide).step (op2b9e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at2ba1 (h : Binary.Site code s 0x2ba1) (w : DataWritable s (gpr s 12 + 0x8) 4) :
    ∃ t, PutBlock s t 0x2ba6 (gpr s 12 + 0x8) (dword s 0) := by
  refine putBlock (n := 32) h 0x2ba6 w (dword s 0)
    (op2ba1 h.wide).step (op2ba1 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2ba1,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2ba1,ToolsArgs.certifyAt]) rfl

theorem at2ba6 [StackModel σ] (h : Cursor code a s 0x2ba6) :
    ∃ t, Cursor code a t 0x2b0d ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0x2b0d (op2ba6 h.wide).step (op2ba6 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2bab (h : Cursor code a s 0x2bab) :
    ∃ t, Cursor code a t 0x2bae ∧ gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2bae (op2bab h.wide).step (op2bab h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2bae (h : Cursor code a s 0x2bae) :
    ∃ t, Cursor code a t 0x2bb1 ∧
      gpr t = setReg (gpr s) 13 ((dword s 13 ||| dword s 3).setWidth 64) ∧ cond t 5 = !((dword s 13 ||| dword s 3) == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x2bb1 (op2bae h.wide).step (op2bae h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 13) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 13 ||| dword s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f]

omit [DataModel σ] in
theorem at2bb1 (h : Cursor code a s 0x2bb1) :
    ∃ t, Cursor code a t 0x2bb5 ∧ gpr t = setReg (gpr s) 14 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 14)) := by
  obtain ⟨t,go,e⟩ := exec h 0x2bb5 (op2bb1 h.wide).step (op2bb1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2bb5 (h : Cursor code a s 0x2bb5) :
    ∃ t, Cursor code a t 0x2bb8 ∧ gpr t = setReg (gpr s) 0 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2bb8 (op2bb5 h.wide).step (op2bb5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2bb8 (h : Cursor code a s 0x2bb8) :
    ∃ t, Cursor code a t 0x2bbc ∧ gpr t = setReg (gpr s) 4 (gpr s 4 + 0x8) := by
  obtain ⟨t,go,e⟩ := exec h 0x2bbc (op2bb8 h.wide).step (op2bb8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 4) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Field
