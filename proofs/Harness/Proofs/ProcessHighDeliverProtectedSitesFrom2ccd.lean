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
theorem step2cca (h : PrivateCursor code a s 0x2cca) :
    ∃ t, PrivateCursor code a t 0x2cce ∧ gpr t = setReg (gpr s) 3 ((octet s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cca h.wide) h 0x2cce (op2cca h.wide).step (op2cca h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2cce (h : PrivateCursor code a s 0x2cce) :
    ∃ t, PrivateCursor code a t 0x2cd1 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 - dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cce h.wide) h 0x2cd1 (op2cce h.wide).step (op2cce h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2cd1 (h : PrivateCursor code a s 0x2cd1) :
    ∃ t, PrivateCursor code a t 0x2cd3 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 0).toNat < (dword s 3).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cd1 h.wide) h 0x2cd3 (op2cd1 h.wide).step (op2cd1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (dword s 3) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem step2cd3 (h : PrivateCursor code a s 0x2cd3) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2f1f else 0x2cd9) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cd3 h.wide) h (if cond s 2 then 0x2f1f else 0x2cd9)
    (op2cd3 h.wide).step (op2cd3 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2f1f else pcAt 0x2cd9) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2cd9 (h : Binary.Site code s 0x2cd9) (w : DataWritable s (gpr s 5 + 0xffffffffffffffa8) 8) :
    ∃ t, CertPut s t 0x2cdd (gpr s 5 + 0xffffffffffffffa8) (gpr s 1) := by
  refine certPutBlock (pin := pinned2cd9 h.wide) (n := 64) h 0x2cdd w (gpr s 1)
    (op2cd9 h.wide).step (op2cd9 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2cd9,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2cd9,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2cdd (h : PrivateCursor code a s 0x2cdd) :
    ∃ t, PrivateCursor code a t 0x2ce0 ∧ gpr t = setReg (gpr s) 1 (((gpr s 3 + 0xffffffffffffffbf).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cdd h.wide) h 0x2ce0 (op2cdd h.wide).step (op2cdd h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2ce0 (h : PrivateCursor code a s 0x2ce0) :
    ∃ t, PrivateCursor code a t 0x2ce2 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ce0 h.wide) h 0x2ce2 (op2ce0 h.wide).step (op2ce0 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2ce2 (h : PrivateCursor code a s 0x2ce2) :
    ∃ t, PrivateCursor code a t 0x2ce5 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 1).toNat < 0xffffffc0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ce2 h.wide) h 0x2ce5 (op2ce2 h.wide).step (op2ce2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (0xffffffc0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2ce5 (h : PrivateCursor code a s 0x2ce5) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2f21 else 0x2ceb) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ce5 h.wide) h (if cond s 2 then 0x2f21 else 0x2ceb)
    (op2ce5 h.wide).step (op2ce5 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2f21 else pcAt 0x2ceb) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2ceb (h : PrivateCursor code a s 0x2ceb)
    (rd : DataReadable s 0x1008a7740 4) :
    ∃ t, PrivateCursor code a t 0x2cf1 ∧ gpr t = setReg (gpr s) 1 ((memLoad s.external 0x1008a7740 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2ceb h.wide) h 0x2cf1 (op2ceb h.wide).step (op2ceb h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2cf1 (h : PrivateCursor code a s 0x2cf1) :
    ∃ t, PrivateCursor code a t 0x2cf6 ∧ gpr t = setReg (gpr s) 2 (0x0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cf1 h.wide) h 0x2cf6 (op2cf1 h.wide).step (op2cf1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2cf6 (h : PrivateCursor code a s 0x2cf6) :
    ∃ t, PrivateCursor code a t 0x2cfc ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 1 == 0x1000) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cf6 h.wide) h 0x2cfc (op2cf6 h.wide).step (op2cf6 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (0x1000) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step2cfc (h : PrivateCursor code a s 0x2cfc) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2f23 else 0x2d02) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2cfc h.wide) h (if cond s 4 then 0x2f23 else 0x2d02)
    (op2cfc h.wide).step (op2cfc h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2f23 else pcAt 0x2d02) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d02 (h : PrivateCursor code a s 0x2d02) :
    ∃ t, PrivateCursor code a t 0x2d05 ∧ gpr t = setReg (gpr s) 14 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d02 h.wide) h 0x2d05 (op2d02 h.wide).step (op2d02 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d05 (h : PrivateCursor code a s 0x2d05) :
    ∃ t, PrivateCursor code a t 0x2d08 ∧ gpr t = setReg (gpr s) 14 (gpr s 14 + gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d05 h.wide) h 0x2d08 (op2d05 h.wide).step (op2d05 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d08 (h : PrivateCursor code a s 0x2d08) :
    ∃ t, PrivateCursor code a t 0x2d0a ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 1 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d08 h.wide) h 0x2d0a (op2d08 h.wide).step (op2d08 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 1 &&& dword s 1) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2d0a (h : PrivateCursor code a s 0x2d0a) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2d63 else 0x2d0c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d0a h.wide) h (if cond s 4 then 0x2d63 else 0x2d0c)
    (op2d0a h.wide).step (op2d0a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2d63 else pcAt 0x2d0c) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2d0c (h : Binary.Site code s 0x2d0c) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc0) 8) :
    ∃ t, CertPut s t 0x2d10 (gpr s 5 + 0xffffffffffffffc0) (gpr s 3) := by
  refine certPutBlock (pin := pinned2d0c h.wide) (n := 64) h 0x2d10 w (gpr s 3)
    (op2d0c h.wide).step (op2d0c h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2d0c,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2d0c,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2d10 (h : PrivateCursor code a s 0x2d10) :
    ∃ t, PrivateCursor code a t 0x2d17 ∧ gpr t = setReg (gpr s) 12 (0x100866741) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d10 h.wide) h 0x2d17 (op2d10 h.wide).step (op2d10 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d17 (h : PrivateCursor code a s 0x2d17) :
    ∃ t, PrivateCursor code a t 0x2d19 ∧ gpr t = setReg (gpr s) 3 ((dword s 3 ^^^ dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d17 h.wide) h 0x2d19 (op2d17 h.wide).step (op2d17 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem step2d19 (h : PrivateCursor code a s 0x2d19)
    (rd : DataReadable s (gpr s 12 + 0xffffffffffffffff) 1) :
    ∃ t, PrivateCursor code a t 0x2d1e ∧
      gpr t = gpr s ∧ cond t 5 = !(memLoad s.external (gpr s 12 + 0xffffffffffffffff) 8 == octet s 8) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d19 h.wide) h 0x2d1e (op2d19 h.wide).step (op2d19 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + 0xffffffffffffffff) 8) (octet s 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step2d1e (h : PrivateCursor code a s 0x2d1e) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2d43 else 0x2d20) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d1e h.wide) h (if cond s 5 then 0x2d43 else 0x2d20)
    (op2d1e h.wide).step (op2d1e h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2d43 else pcAt 0x2d20) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d20 (h : PrivateCursor code a s 0x2d20) :
    ∃ t, PrivateCursor code a t 0x2d23 ∧ gpr t = setReg (gpr s) 15 ((dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d20 h.wide) h 0x2d23 (op2d20 h.wide).step (op2d20 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d23 (h : PrivateCursor code a s 0x2d23) :
    ∃ t, PrivateCursor code a t 0x2d26 ∧ gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d23 h.wide) h 0x2d26 (op2d23 h.wide).step (op2d23 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d26 (h : PrivateCursor code a s 0x2d26) :
    ∃ t, PrivateCursor code a t 0x2d29 ∧ gpr t = setReg (gpr s) 6 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d26 h.wide) h 0x2d29 (op2d26 h.wide).step (op2d26 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step2d29 (h : PrivateCursor code a s 0x2d29)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc0) 8) :
    ∃ t, PrivateCursor code a t 0x2d2d ∧ gpr t = setReg (gpr s) 2 (memLoad s.external (gpr s 5 + 0xffffffffffffffc0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d29 h.wide) h 0x2d2d (op2d29 h.wide).step (op2d29 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2d2d [StackModel σ] (h : Binary.Site code s 0x2d2d)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2d32) :=
  certDirect h w 0x9e 0x2d32 0xffffd36c rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2d32 (h : PrivateCursor code a s 0x2d32) :
    ∃ t, PrivateCursor code a t 0x2d34 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d32 h.wide) h 0x2d34 (op2d32 h.wide).step (op2d32 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2d34 (h : PrivateCursor code a s 0x2d34) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2f1f else 0x2d3a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d34 h.wide) h (if cond s 4 then 0x2f1f else 0x2d3a)
    (op2d34 h.wide).step (op2d34 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2f1f else pcAt 0x2d3a) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2d3a (h : PrivateCursor code a s 0x2d3a)
    (rd : DataReadable s 0x1008a7740 4) :
    ∃ t, PrivateCursor code a t 0x2d40 ∧ gpr t = setReg (gpr s) 1 ((memLoad s.external 0x1008a7740 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d3a h.wide) h 0x2d40 (op2d3a h.wide).step (op2d3a h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d40 (h : PrivateCursor code a s 0x2d40) :
    ∃ t, PrivateCursor code a t 0x2d43 ∧ gpr t = setReg (gpr s) 8 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d40 h.wide) h 0x2d43 (op2d40 h.wide).step (op2d40 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 8) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d43 (h : PrivateCursor code a s 0x2d43) :
    ∃ t, PrivateCursor code a t 0x2d46 ∧ gpr t = setReg (gpr s) 3 (gpr s 3 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d43 h.wide) h 0x2d46 (op2d43 h.wide).step (op2d43 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d46 (h : PrivateCursor code a s 0x2d46) :
    ∃ t, PrivateCursor code a t 0x2d48 ∧ gpr t = setReg (gpr s) 0 ((dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d46 h.wide) h 0x2d48 (op2d46 h.wide).step (op2d46 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d48 (h : PrivateCursor code a s 0x2d48) :
    ∃ t, PrivateCursor code a t 0x2d4c ∧ gpr t = setReg (gpr s) 12 (gpr s 12 + 0x41) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d48 h.wide) h 0x2d4c (op2d48 h.wide).step (op2d48 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d4c (h : PrivateCursor code a s 0x2d4c) :
    ∃ t, PrivateCursor code a t 0x2d4f ∧
      gpr t = gpr s ∧ cond t 2 = decide ((gpr s 3).toNat < (gpr s 0).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d4c h.wide) h 0x2d4f (op2d4c h.wide).step (op2d4c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 3) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem step2d4f (h : PrivateCursor code a s 0x2d4f) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2d19 else 0x2d51) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d4f h.wide) h (if cond s 2 then 0x2d19 else 0x2d51)
    (op2d4f h.wide).step (op2d4f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2d19 else pcAt 0x2d51) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d51 (h : PrivateCursor code a s 0x2d51) :
    ∃ t, PrivateCursor code a t 0x2d54 ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 8 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d51 h.wide) h 0x2d54 (op2d51 h.wide).step (op2d51 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 8 &&& octet s 8) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2d54 (h : PrivateCursor code a s 0x2d54) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2da2 else 0x2d56) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d54 h.wide) h (if cond s 4 then 0x2da2 else 0x2d56)
    (op2d54 h.wide).step (op2d54 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2da2 else pcAt 0x2d56) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d56 (h : PrivateCursor code a s 0x2d56) :
    ∃ t, PrivateCursor code a t 0x2d5d ∧ gpr t = setReg (gpr s) 12 (0x1003666b0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d56 h.wide) h 0x2d5d (op2d56 h.wide).step (op2d56 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem step2d5d (h : PrivateCursor code a s 0x2d5d)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc0) 8) :
    ∃ t, PrivateCursor code a t 0x2d61 ∧ gpr t = setReg (gpr s) 3 (memLoad s.external (gpr s 5 + 0xffffffffffffffc0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d5d h.wide) h 0x2d61 (op2d5d h.wide).step (op2d5d h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem step2d61 [StackModel σ] (h : PrivateCursor code a s 0x2d61) :
    ∃ t, PrivateCursor code a t 0x2d65 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d61 h.wide) h 0x2d65 (op2d61 h.wide).step (op2d61 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d63 (h : PrivateCursor code a s 0x2d63) :
    ∃ t, PrivateCursor code a t 0x2d65 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d63 h.wide) h 0x2d65 (op2d63 h.wide).step (op2d63 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d65 (h : PrivateCursor code a s 0x2d65) :
    ∃ t, PrivateCursor code a t 0x2d67 ∧ gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d65 h.wide) h 0x2d67 (op2d65 h.wide).step (op2d65 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem step2d67 (h : PrivateCursor code a s 0x2d67)
    (rd : DataReadable s (gpr s 14 + (gpr s 1 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2d6b ∧ gpr t = setReg (gpr s) 2 (mergeGPR 8 (memLoad s.external (gpr s 14 + (gpr s 1 <<< (0 : Nat)) + 0x0) 8) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d67 h.wide) h 0x2d6b (op2d67 h.wide).step (op2d67 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d6b (h : PrivateCursor code a s 0x2d6b) :
    ∃ t, PrivateCursor code a t 0x2d6e ∧ gpr t = setReg (gpr s) 6 (((gpr s 2 + 0xffffffffffffffd0).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d6b h.wide) h 0x2d6e (op2d6b h.wide).step (op2d6b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d6e (h : PrivateCursor code a s 0x2d6e) :
    ∃ t, PrivateCursor code a t 0x2d72 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 6).toNat < 0xa) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d6e h.wide) h 0x2d72 (op2d6e h.wide).step (op2d6e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) (0xa) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2d72 (h : PrivateCursor code a s 0x2d72) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2d95 else 0x2d74) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d72 h.wide) h (if cond s 2 then 0x2d95 else 0x2d74)
    (op2d72 h.wide).step (op2d72 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2d95 else pcAt 0x2d74) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d74 (h : PrivateCursor code a s 0x2d74) :
    ∃ t, PrivateCursor code a t 0x2d76 ∧ gpr t = setReg (gpr s) 6 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d74 h.wide) h 0x2d76 (op2d74 h.wide).step (op2d74 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d76 (h : PrivateCursor code a s 0x2d76) :
    ∃ t, PrivateCursor code a t 0x2d7a ∧ gpr t = setReg (gpr s) 6 (mergeGPR 8 (octet s 6 &&& 0xdf) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d76 h.wide) h 0x2d7a (op2d76 h.wide).step (op2d76 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d7a (h : PrivateCursor code a s 0x2d7a) :
    ∃ t, PrivateCursor code a t 0x2d7e ∧ gpr t = setReg (gpr s) 6 (mergeGPR 8 (octet s 6 + 0xbf) (gpr s 6)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d7a h.wide) h 0x2d7e (op2d7a h.wide).step (op2d7a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d7e (h : PrivateCursor code a s 0x2d7e) :
    ∃ t, PrivateCursor code a t 0x2d82 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((octet s 6).toNat < 0x1a) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d7e h.wide) h 0x2d82 (op2d7e h.wide).step (op2d7e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 6) (0x1a) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2d82 (h : PrivateCursor code a s 0x2d82) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2d95 else 0x2d84) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d82 h.wide) h (if cond s 2 then 0x2d95 else 0x2d84)
    (op2d82 h.wide).step (op2d82 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2d95 else pcAt 0x2d84) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d84 (h : PrivateCursor code a s 0x2d84) :
    ∃ t, PrivateCursor code a t 0x2d87 ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 2 == 0x5f) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d84 h.wide) h 0x2d87 (op2d84 h.wide).step (op2d84 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 2) (0x5f) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step2d87 (h : PrivateCursor code a s 0x2d87) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2d95 else 0x2d89) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d87 h.wide) h (if cond s 4 then 0x2d95 else 0x2d89)
    (op2d87 h.wide).step (op2d87 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2d95 else pcAt 0x2d89) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d89 (h : PrivateCursor code a s 0x2d89) :
    ∃ t, PrivateCursor code a t 0x2d8c ∧ gpr t = setReg (gpr s) 2 ((octet s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d89 h.wide) h 0x2d8c (op2d89 h.wide).step (op2d89 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2d8c (h : PrivateCursor code a s 0x2d8c) :
    ∃ t, PrivateCursor code a t 0x2d8f ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 2 == 0x2d) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d8c h.wide) h 0x2d8f (op2d8c h.wide).step (op2d8c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (0x2d) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step2d8f (h : PrivateCursor code a s 0x2d8f) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2f1f else 0x2d95) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d8f h.wide) h (if cond s 5 then 0x2f1f else 0x2d95)
    (op2d8f h.wide).step (op2d8f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2f1f else pcAt 0x2d95) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d95 (h : PrivateCursor code a s 0x2d95) :
    ∃ t, PrivateCursor code a t 0x2d98 ∧ gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d95 h.wide) h 0x2d98 (op2d95 h.wide).step (op2d95 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
