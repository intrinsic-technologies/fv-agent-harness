import Harness.Proofs.ProcessHighDeliverOps
import Harness.Proofs.HighTextFrame
import Harness.Proofs.ServiceHistoryDeliverySites

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Replay
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open ServiceElf.Transport (CertWalk CertCursor certExec)
open Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

theorem step2e67 (h : CertCursor code a s 0x2e67) :
    ∃ t, CertCursor code a t (if cond s 4 then 0x2f1f else 0x2e6d) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e67 h.wide) h (if cond s 4 then 0x2f1f else 0x2e6d)
    (op2e67 h.wide).step (op2e67 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2f1f else pcAt 0x2e6d) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2e6d (h : CertCursor code a s 0x2e6d) :
    ∃ t, CertCursor code a t 0x2e74 ∧ gpr t = setReg (gpr s) 2 (0x1004666b0) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e6d h.wide) h 0x2e74 (op2e6d h.wide).step (op2e6d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2e74 (h : Binary.Site code s 0x2e74) (w : DataWritable s (gpr s 14 + (gpr s 2 <<< (0 : Nat)) + 0x8) 4) :
    ∃ t, CertPut s t 0x2e79 (gpr s 14 + (gpr s 2 <<< (0 : Nat)) + 0x8) (dword s 3) := by
  refine certPutBlock (pin := pinned2e74 h.wide) (n := 32) h 0x2e79 w (dword s 3)
    (op2e74 h.wide).step (op2e74 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2e74,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2e74,ToolsArgs.certifyAt]) rfl

theorem step2e79 (h : Binary.Site code s 0x2e79) (w : DataWritable s (gpr s 14 + (gpr s 2 <<< (0 : Nat)) + 0xc) 4) :
    ∃ t, CertPut s t 0x2e7e (gpr s 14 + (gpr s 2 <<< (0 : Nat)) + 0xc) (dword s 13) := by
  refine certPutBlock (pin := pinned2e79 h.wide) (n := 32) h 0x2e7e w (dword s 13)
    (op2e79 h.wide).step (op2e79 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2e79,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2e79,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2e7e (h : CertCursor code a s 0x2e7e) :
    ∃ t, CertCursor code a t 0x2e81 ∧ gpr t = setReg (gpr s) 13 ((dword s 13 + dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e7e h.wide) h 0x2e81 (op2e7e h.wide).step (op2e7e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem step2e81 (h : CertCursor code a s 0x2e81)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffa0) 8) :
    ∃ t, CertCursor code a t 0x2e85 ∧ gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + 0xffffffffffffffa0) 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e81 h.wide) h 0x2e85 (op2e81 h.wide).step (op2e81 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e85 (h : CertCursor code a s 0x2e85) :
    ∃ t, CertCursor code a t 0x2e88 ∧ gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e85 h.wide) h 0x2e88 (op2e85 h.wide).step (op2e85 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem step2e88 (h : CertCursor code a s 0x2e88)
    (rd : DataReadable s 0x1003666b0 1) :
    ∃ t, CertCursor code a t 0x2e8f ∧ gpr t = setReg (gpr s) 1 ((memLoad s.external 0x1003666b0 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e88 h.wide) h 0x2e8f (op2e88 h.wide).step (op2e88 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e8f (h : CertCursor code a s 0x2e8f) :
    ∃ t, CertCursor code a t 0x2e92 ∧
      gpr t = gpr s ∧ cond t 3 = !decide ((gpr s 6).toNat < (gpr s 1).toNat) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e8f h.wide) h 0x2e92 (op2e8f h.wide).step (op2e8f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 6) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem step2e92 (h : CertCursor code a s 0x2e92) :
    ∃ t, CertCursor code a t (if cond s 3 then 0x2e9d else 0x2e94) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e92 h.wide) h (if cond s 3 then 0x2e9d else 0x2e94)
    (op2e92 h.wide).step (op2e92 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 3 then pcAt 0x2e9d else pcAt 0x2e94) = _; cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2e94 (h : CertCursor code a s 0x2e94) :
    ∃ t, CertCursor code a t 0x2e97 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 13 == dword s 15) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e94 h.wide) h 0x2e97 (op2e94 h.wide).step (op2e94 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) (dword s 15) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step2e97 (h : CertCursor code a s 0x2e97) :
    ∃ t, CertCursor code a t (if cond s 5 then 0x2c89 else 0x2e9d) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e97 h.wide) h (if cond s 5 then 0x2c89 else 0x2e9d)
    (op2e97 h.wide).step (op2e97 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2c89 else pcAt 0x2e9d) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2e9d (h : CertCursor code a s 0x2e9d) :
    ∃ t, CertCursor code a t 0x2e9f ∧ gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e9d h.wide) h 0x2e9f (op2e9d h.wide).step (op2e9d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e9f (h : CertCursor code a s 0x2e9f) :
    ∃ t, CertCursor code a t 0x2ea2 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((gpr s 6).toNat < (gpr s 1).toNat) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2e9f h.wide) h 0x2ea2 (op2e9f h.wide).step (op2e9f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 6) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem step2ea2 (h : CertCursor code a s 0x2ea2) :
    ∃ t, CertCursor code a t (if cond s 2 then 0x2f21 else 0x2ea4) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ea2 h.wide) h (if cond s 2 then 0x2f21 else 0x2ea4)
    (op2ea2 h.wide).step (op2ea2 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2f21 else pcAt 0x2ea4) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2ea4 (h : CertCursor code a s 0x2ea4) :
    ∃ t, CertCursor code a t 0x2ea9 ∧ gpr t = setReg (gpr s) 2 (0x0) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ea4 h.wide) h 0x2ea9 (op2ea4 h.wide).step (op2ea4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2ea9 (h : CertCursor code a s 0x2ea9) :
    ∃ t, CertCursor code a t 0x2eac ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 13 == dword s 15) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ea9 h.wide) h 0x2eac (op2ea9 h.wide).step (op2ea9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) (dword s 15) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step2eac (h : CertCursor code a s 0x2eac)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffb0) 8) :
    ∃ t, CertCursor code a t 0x2eb0 ∧ gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + 0xffffffffffffffb0) 64) ∧ cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2eac h.wide) h 0x2eb0 (op2eac h.wide).step (op2eac h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by simp [op2eac,ToolsArgs.certifyAt]) rfl
    rw [CoreTransfer.cond,f]
    rfl

theorem step2eb0 (h : CertCursor code a s 0x2eb0) :
    ∃ t, CertCursor code a t (if cond s 5 then 0x2f23 else 0x2eb2) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2eb0 h.wide) h (if cond s 5 then 0x2f23 else 0x2eb2)
    (op2eb0 h.wide).step (op2eb0 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2f23 else pcAt 0x2eb2) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2eb2 (h : CertCursor code a s 0x2eb2)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffd4) 4) :
    ∃ t, CertCursor code a t 0x2eb5 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + 0xffffffffffffffd4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2eb2 h.wide) h 0x2eb5 (op2eb2 h.wide).step (op2eb2 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2eb5 (h : CertCursor code a s 0x2eb5) :
    ∃ t, CertCursor code a t 0x2eb7 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2eb5 h.wide) h 0x2eb7 (op2eb5 h.wide).step (op2eb5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2eb7 (h : CertCursor code a s 0x2eb7) :
    ∃ t, CertCursor code a t (if cond s 4 then 0x2ec2 else 0x2eb9) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2eb7 h.wide) h (if cond s 4 then 0x2ec2 else 0x2eb9)
    (op2eb7 h.wide).step (op2eb7 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2ec2 else pcAt 0x2eb9) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2eb9 (h : CertCursor code a s 0x2eb9)
    (rd : DataReadable s 0x1008a7740 4) :
    ∃ t, CertCursor code a t 0x2ec0 ∧
      gpr t = gpr s ∧ cond t 4 = (memLoad s.external 0x1008a7740 32 == 0) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2eb9 h.wide) h 0x2ec0 (op2eb9 h.wide).step (op2eb9 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external 0x1008a7740 32) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step2ec0 (h : CertCursor code a s 0x2ec0) :
    ∃ t, CertCursor code a t (if cond s 4 then 0x2f1f else 0x2ec2) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ec0 h.wide) h (if cond s 4 then 0x2f1f else 0x2ec2)
    (op2ec0 h.wide).step (op2ec0 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2f1f else pcAt 0x2ec2) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2ec2 (h : CertCursor code a s 0x2ec2) :
    ∃ t, CertCursor code a t 0x2ec4 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ec2 h.wide) h 0x2ec4 (op2ec2 h.wide).step (op2ec2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem step2ec4 (h : CertCursor code a s 0x2ec4) :
    ∃ t, CertCursor code a t (if cond s 4 then 0x2f32 else 0x2ec6) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ec4 h.wide) h (if cond s 4 then 0x2f32 else 0x2ec6)
    (op2ec4 h.wide).step (op2ec4 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2f32 else pcAt 0x2ec6) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2ec6 (h : CertCursor code a s 0x2ec6)
    (rd : DataReadable s 0x100466730 4) :
    ∃ t, CertCursor code a t 0x2ecc ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external 0x100466730 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ec6 h.wide) h 0x2ecc (op2ec6 h.wide).step (op2ec6 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2ecc (h : CertCursor code a s 0x2ecc) :
    ∃ t, CertCursor code a t 0x2ed2 ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((gpr s 0).toNat ≤ 0x3fffff) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ecc h.wide) h 0x2ed2 (op2ecc h.wide).step (op2ecc h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0x3fffff) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem step2ed2 (h : CertCursor code a s 0x2ed2) :
    ∃ t, CertCursor code a t (if cond s 7 then 0x2f1f else 0x2ed4) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ed2 h.wide) h (if cond s 7 then 0x2f1f else 0x2ed4)
    (op2ed2 h.wide).step (op2ed2 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2f1f else pcAt 0x2ed4) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2ed4 (h : CertCursor code a s 0x2ed4) :
    ∃ t, CertCursor code a t 0x2ed8 ∧ gpr t = setReg (gpr s) 1 ((gpr s 0 + 0x1)) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ed4 h.wide) h 0x2ed8 (op2ed4 h.wide).step (op2ed4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2ed8 (h : Binary.Site code s 0x2ed8) (w : DataWritable s 0x100466730 4) :
    ∃ t, CertPut s t 0x2ede 0x100466730 (dword s 1) := by
  refine certPutBlock (pin := pinned2ed8 h.wide) (n := 32) h 0x2ede w (dword s 1)
    (op2ed8 h.wide).step (op2ed8 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2ed8,ToolsArgs.certifyAt,movM32R32LowEffect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2ed8,ToolsArgs.certifyAt,movM32R32LowEffect]) rfl

omit [DataModel σ] in
theorem step2ede (h : CertCursor code a s 0x2ede) :
    ∃ t, CertCursor code a t 0x2ee5 ∧ gpr t = setReg (gpr s) 1 (0x100466740) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ede h.wide) h 0x2ee5 (op2ede h.wide).step (op2ede h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2ee5 (h : Binary.Site code s 0x2ee5) (w : DataWritable s (gpr s 0 + (gpr s 1 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, CertPut s t 0x2ee9 (gpr s 0 + (gpr s 1 <<< (0 : Nat)) + 0x0) (0x2c#8) := by
  refine certPutBlock (pin := pinned2ee5 h.wide) (n := 8) h 0x2ee9 w (0x2c#8)
    (op2ee5 h.wide).step (op2ee5 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2ee5,ToolsArgs.certifyAt,movM8Imm8Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2ee5,ToolsArgs.certifyAt,movM8Imm8Effect]) rfl

omit [DataModel σ] in
theorem step2ee9 (h : CertCursor code a s 0x2ee9) :
    ∃ t, CertCursor code a t 0x2eec ∧ gpr t = setReg (gpr s) 14 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ee9 h.wide) h 0x2eec (op2ee9 h.wide).step (op2ee9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2eec (h : CertCursor code a s 0x2eec) :
    ∃ t, CertCursor code a t 0x2ef3 ∧ gpr t = setReg (gpr s) 14 ((dword s 14 ^^^ 0x3fffff).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2eec h.wide) h 0x2ef3 (op2eec h.wide).step (op2eec h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2ef3 (h : CertCursor code a s 0x2ef3) :
    ∃ t, CertCursor code a t 0x2ef7 ∧ gpr t = setReg (gpr s) 2 ((gpr s 0 + (gpr s 1 <<< (0 : Nat)) + 0x0)) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ef3 h.wide) h 0x2ef7 (op2ef3 h.wide).step (op2ef3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2ef7 (h : CertCursor code a s 0x2ef7) :
    ∃ t, CertCursor code a t 0x2efa ∧ gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2ef7 h.wide) h 0x2efa (op2ef7 h.wide).step (op2ef7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem step2efa (h : CertCursor code a s 0x2efa)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffb8) 8) :
    ∃ t, CertCursor code a t 0x2efe ∧ gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 5 + 0xffffffffffffffb8) 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2efa h.wide) h 0x2efe (op2efa h.wide).step (op2efa h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2efe (h : CertCursor code a s 0x2efe) :
    ∃ t, CertCursor code a t 0x2f01 ∧ gpr t = setReg (gpr s) 1 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2efe h.wide) h 0x2f01 (op2efe h.wide).step (op2efe h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2f01 [StackModel σ] (h : Binary.Site code s 0x2f01)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x3fbe (pcAt 0x2f06) :=
  certDirect h w 0x3fbe 0x2f06 0x10b8 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2f06 (h : CertCursor code a s 0x2f06) :
    ∃ t, CertCursor code a t 0x2f09 ∧ gpr t = setReg (gpr s) 1 (((gpr s 0 + 0xffffffffffffffff).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f06 h.wide) h 0x2f09 (op2f06 h.wide).step (op2f06 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f09 (h : CertCursor code a s 0x2f09) :
    ∃ t, CertCursor code a t 0x2f0c ∧
      gpr t = gpr s ∧ cond t 3 = !decide ((dword s 1).toNat < (dword s 14).toNat) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f09 h.wide) h 0x2f0c (op2f09 h.wide).step (op2f09 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (dword s 14) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem step2f0c (h : CertCursor code a s 0x2f0c)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertCursor code a t 0x2f10 ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) ∧ cond t 3 = cond s 3 := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f0c h.wide) h 0x2f10 (op2f0c h.wide).step (op2f0c h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by simp [op2f0c,ToolsArgs.certifyAt]) rfl
    rw [CoreTransfer.cond,f]
    rfl

theorem step2f10 (h : CertCursor code a s 0x2f10) :
    ∃ t, CertCursor code a t (if cond s 3 then 0x2f1f else 0x2f12) ∧
      gpr t = gpr s ∧ ServiceElf.Transport.CertStep s t := by
  let op := op2f10 h.wide
  obtain ⟨t,step,r,e⟩ := op.step s h.ready (h.toSite.part _ rfl rfl) h.rip
  have eq : t.external = s.external :=
    op.writes s h.ready (h.toSite.part _ rfl rfl) h.rip t step
  have dest : t.RIP = pcAt (if cond s 3 then 0x2f1f else 0x2f12) := by
    rw [e.rip]
    change (if cond s 3 then pcAt 0x2f1f else pcAt 0x2f12) = _
    cases cond s 3 <;> rfl
  have edge := ServiceElf.Transport.certRecord (pin := pinned2f10 h.wide)
    h.toSite op.step op.writes h.rip rfl rfl step
    (by rw [dest]; split <;> decide)
  refine ⟨t,⟨⟨⟨r,dest,h.wide,CodeIn.of_external_eq eq h.text⟩,
    h.route.join (.cons (by rw [Member,h.rip]; decide) step (.nil _)),eq.trans h.mem⟩,
    h.cert.join (.one edge)⟩,?_,edge⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step2f12 (h : Binary.Site code s 0x2f12) (l : Layout s.external)
    (ok : Writable (0x100466730) 4) :
    ∃ t, CertPut s t 0x2f18 (0x100466730) (memLoad s.external 0x100466730 32 + dword s 0) := by
  refine certPutBlock (pin := pinned2f12 h.wide) (n := 32) h 0x2f18 (l.write ok) (memLoad s.external 0x100466730 32 + dword s 0)
    (op2f12 h.wide).step (op2f12 h.wide).writes ⟨h.rip,l.write ok,l.rmw _ _ ok⟩
    rfl rfl (by simp only [op2f12,ToolsArgs.certifyAt,addMREffect,applyWrites,List.foldl_cons,List.foldl_nil,Write.apply,Operand.write,Operand.read]; rfl) rfl ?_
  intro t e r
  exact e.agrees.agree (.reg r)
    (by simp [op2f12,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2f18 (h : CertCursor code a s 0x2f18) :
    ∃ t, CertCursor code a t 0x2f1d ∧ gpr t = setReg (gpr s) 0 (0x2) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f18 h.wide) h 0x2f1d (op2f18 h.wide).step (op2f18 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step2f1d [StackModel σ] (h : CertCursor code a s 0x2f1d) :
    ∃ t, CertCursor code a t 0x2f3b ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f1d h.wide) h 0x2f3b (op2f1d h.wide).step (op2f1d h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2f1f (h : CertCursor code a s 0x2f1f) :
    ∃ t, CertCursor code a t 0x2f21 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f1f h.wide) h 0x2f21 (op2f1f h.wide).step (op2f1f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f21 (h : CertCursor code a s 0x2f21) :
    ∃ t, CertCursor code a t 0x2f23 ∧ gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f21 h.wide) h 0x2f23 (op2f21 h.wide).step (op2f21 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f23 (h : CertCursor code a s 0x2f23) :
    ∃ t, CertCursor code a t 0x2f27 ∧ gpr t = setReg (gpr s) 4 (gpr s 4 + 0x38) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f23 h.wide) h 0x2f27 (op2f23 h.wide).step (op2f23 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 4) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f32 (h : CertCursor code a s 0x2f32) :
    ∃ t, CertCursor code a t 0x2f37 ∧ gpr t = setReg (gpr s) 0 (0x3) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f32 h.wide) h 0x2f37 (op2f32 h.wide).step (op2f32 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step2f37 (h : CertCursor code a s 0x2f37)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertCursor code a t 0x2f3b ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f37 h.wide) h 0x2f3b (op2f37 h.wide).step (op2f37 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2f3b (h : Binary.Site code s 0x2f3b) (w : DataWritable s 0x100166694 4) :
    ∃ t, CertPut s t 0x2f41 0x100166694 (dword s 0) := by
  refine certPutBlock (pin := pinned2f3b h.wide) (n := 32) h 0x2f41 w (dword s 0)
    (op2f3b h.wide).step (op2f3b h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2f3b,ToolsArgs.certifyAt,movM32R32LowEffect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2f3b,ToolsArgs.certifyAt,movM32R32LowEffect]) rfl

omit [DataModel σ] in
theorem step2f41 (h : CertCursor code a s 0x2f41) :
    ∃ t, CertCursor code a t 0x2f44 ∧ gpr t = setReg (gpr s) 0 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f41 h.wide) h 0x2f44 (op2f41 h.wide).step (op2f41 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2f44 (h : CertCursor code a s 0x2f44) :
    ∃ t, CertCursor code a t 0x2f46 ∧ gpr t = setReg (gpr s) 2 ((dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f44 h.wide) h 0x2f46 (op2f44 h.wide).step (op2f44 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2f46 [StackModel σ] (h : CertCursor code a s 0x2f46) :
    ∃ t, CertCursor code a t 0x2f23 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := certExec (pin := pinned2f46 h.wide) h 0x2f23 (op2f46 h.wide).step (op2f46 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Replay
