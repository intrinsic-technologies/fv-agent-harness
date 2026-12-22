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
theorem step2d98 (h : PrivateCursor code a s 0x2d98) :
    ∃ t, PrivateCursor code a t 0x2d9b ∧
      gpr t = gpr s ∧ cond t 5 = !(gpr s 3 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d98 h.wide) h 0x2d9b (op2d98 h.wide).step (op2d98 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 3) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step2d9b (h : PrivateCursor code a s 0x2d9b) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2d67 else 0x2d9d) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d9b h.wide) h (if cond s 5 then 0x2d67 else 0x2d9d)
    (op2d9b h.wide).step (op2d9b h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2d67 else pcAt 0x2d9d) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2d9d (h : PrivateCursor code a s 0x2d9d) :
    ∃ t, PrivateCursor code a t 0x2da0 ∧ gpr t = setReg (gpr s) 2 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2d9d h.wide) h 0x2da0 (op2d9d h.wide).step (op2d9d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2da0 [StackModel σ] (h : PrivateCursor code a s 0x2da0) :
    ∃ t, PrivateCursor code a t 0x2daf ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2da0 h.wide) h 0x2daf (op2da0 h.wide).step (op2da0 h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2daf (h : PrivateCursor code a s 0x2daf) :
    ∃ t, PrivateCursor code a t 0x2db2 ∧ gpr t = setReg (gpr s) 1 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2daf h.wide) h 0x2db2 (op2daf h.wide).step (op2daf h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2db2 (h : PrivateCursor code a s 0x2db2) :
    ∃ t, PrivateCursor code a t 0x2db6 ∧ gpr t = setReg (gpr s) 1 (gpr s 1 <<< (0x6 : Nat)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2db2 h.wide) h 0x2db6 (op2db2 h.wide).step (op2db2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2db6 (h : PrivateCursor code a s 0x2db6) :
    ∃ t, PrivateCursor code a t 0x2db9 ∧ gpr t = setReg (gpr s) 1 (gpr s 1 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2db6 h.wide) h 0x2db9 (op2db6 h.wide).step (op2db6 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2db9 (h : PrivateCursor code a s 0x2db9) :
    ∃ t, PrivateCursor code a t 0x2dc0 ∧ gpr t = setReg (gpr s) 0 (0x100866740) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2db9 h.wide) h 0x2dc0 (op2db9 h.wide).step (op2db9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2dc0 (h : PrivateCursor code a s 0x2dc0) :
    ∃ t, PrivateCursor code a t 0x2dc4 ∧ gpr t = setReg (gpr s) 7 ((gpr s 0 + (gpr s 1 <<< (0 : Nat)) + 0x0)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2dc0 h.wide) h 0x2dc4 (op2dc0 h.wide).step (op2dc0 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2dc4 (h : PrivateCursor code a s 0x2dc4) :
    ∃ t, PrivateCursor code a t 0x2dc7 ∧ gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2dc4 h.wide) h 0x2dc7 (op2dc4 h.wide).step (op2dc4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step2dc7 (h : Binary.Site code s 0x2dc7) (w : DataWritable s (gpr s 7 + 0xffffffffffffffff) 1) :
    ∃ t, CertPut s t 0x2dcb (gpr s 7 + 0xffffffffffffffff) (octet s 8) := by
  refine certPutBlock (pin := pinned2dc7 h.wide) (n := 8) h 0x2dcb w (octet s 8)
    (op2dc7 h.wide).step (op2dc7 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2dc7,ToolsArgs.certifyAt,movM8R8Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2dc7,ToolsArgs.certifyAt,movM8R8Effect]) rfl

omit [DataModel σ] in
theorem step2dcb (h : PrivateCursor code a s 0x2dcb) :
    ∃ t, PrivateCursor code a t 0x2dce ∧ gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2dcb h.wide) h 0x2dce (op2dcb h.wide).step (op2dcb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step2dce [StackModel σ] (h : Binary.Site code s 0x2dce)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x1f (pcAt 0x2dd3) :=
  certDirect h w 0x1f 0x2dd3 0xffffd24c rfl rfl rfl rfl (by decide)

theorem step2dd3 (h : PrivateCursor code a s 0x2dd3)
    (rd : DataReadable s 0x1008a7740 4) :
    ∃ t, PrivateCursor code a t 0x2dd9 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external 0x1008a7740 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2dd3 h.wide) h 0x2dd9 (op2dd3 h.wide).step (op2dd3 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2dd9 (h : PrivateCursor code a s 0x2dd9) :
    ∃ t, PrivateCursor code a t 0x2ddc ∧ gpr t = setReg (gpr s) 1 (((gpr s 0 + 0x1).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2dd9 h.wide) h 0x2ddc (op2dd9 h.wide).step (op2dd9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2ddc (h : Binary.Site code s 0x2ddc) (w : DataWritable s 0x1008a7740 4) :
    ∃ t, CertPut s t 0x2de2 0x1008a7740 (dword s 1) := by
  refine certPutBlock (pin := pinned2ddc h.wide) (n := 32) h 0x2de2 w (dword s 1)
    (op2ddc h.wide).step (op2ddc h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2ddc,ToolsArgs.certifyAt,movM32R32LowEffect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2ddc,ToolsArgs.certifyAt,movM32R32LowEffect]) rfl

omit [DataModel σ] in
theorem step2de2 (h : PrivateCursor code a s 0x2de2) :
    ∃ t, PrivateCursor code a t 0x2de9 ∧ gpr t = setReg (gpr s) 2 (0x1004666b0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2de2 h.wide) h 0x2de9 (op2de2 h.wide).step (op2de2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2de9 (h : PrivateCursor code a s 0x2de9)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffa8) 8) :
    ∃ t, PrivateCursor code a t 0x2ded ∧ gpr t = setReg (gpr s) 1 (memLoad s.external (gpr s 5 + 0xffffffffffffffa8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2de9 h.wide) h 0x2ded (op2de9 h.wide).step (op2de9 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2ded (h : Binary.Site code s 0x2ded) (w : DataWritable s (gpr s 1 + (gpr s 2 <<< (0 : Nat)) + 0x4) 4) :
    ∃ t, CertPut s t 0x2df1 (gpr s 1 + (gpr s 2 <<< (0 : Nat)) + 0x4) (dword s 0) := by
  refine certPutBlock (pin := pinned2ded h.wide) (n := 32) h 0x2df1 w (dword s 0)
    (op2ded h.wide).step (op2ded h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2ded,ToolsArgs.certifyAt,movM32R32LowEffect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2ded,ToolsArgs.certifyAt,movM32R32LowEffect]) rfl

omit [DataModel σ] in
theorem step2df1 (h : PrivateCursor code a s 0x2df1) :
    ∃ t, PrivateCursor code a t 0x2df4 ∧ gpr t = setReg (gpr s) 13 ((dword s 13 + dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2df1 h.wide) h 0x2df4 (op2df1 h.wide).step (op2df1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem step2df4 (h : Binary.Site code s 0x2df4) (l : Layout s.external)
    (ok : Writable ((gpr s 5 + 0xffffffffffffffd4)) 4) :
    ∃ t, CertPut s t 0x2df7 ((gpr s 5 + 0xffffffffffffffd4)) (memLoad s.external (gpr s 5 + 0xffffffffffffffd4) 32 + 1) := by
  refine certPutBlock (pin := pinned2df4 h.wide) (n := 32) h 0x2df7 (l.write ok) (memLoad s.external (gpr s 5 + 0xffffffffffffffd4) 32 + 1)
    (op2df4 h.wide).step (op2df4 h.wide).writes ⟨h.rip,l.write ok,l.rmw _ _ ok⟩
    rfl rfl (by simp only [op2df4,ToolsArgs.certifyAt,incMEffect,applyWrites,List.foldl_cons,List.foldl_nil,Write.apply,Operand.write,Operand.read]; rfl) rfl ?_
  intro t e r
  exact e.agrees.agree (.reg r)
    (by simp [op2df4,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2df7 (h : PrivateCursor code a s 0x2df7) :
    ∃ t, PrivateCursor code a t 0x2dfa ∧ gpr t = setReg (gpr s) 3 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2df7 h.wide) h 0x2dfa (op2df7 h.wide).step (op2df7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

theorem step2dfa (h : PrivateCursor code a s 0x2dfa)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, PrivateCursor code a t 0x2dfe ∧ gpr t = setReg (gpr s) 15 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2dfa h.wide) h 0x2dfe (op2dfa h.wide).step (op2dfa h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2dfe (h : PrivateCursor code a s 0x2dfe) :
    ∃ t, PrivateCursor code a t 0x2e01 ∧ gpr t = setReg (gpr s) 0 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2dfe h.wide) h 0x2e01 (op2dfe h.wide).step (op2dfe h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e01 (h : PrivateCursor code a s 0x2e01) :
    ∃ t, PrivateCursor code a t 0x2e03 ∧ gpr t = setReg (gpr s) 0 ((dword s 0 - dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e01 h.wide) h 0x2e03 (op2e01 h.wide).step (op2e01 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e03 (h : PrivateCursor code a s 0x2e03) :
    ∃ t, PrivateCursor code a t 0x2e06 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 0).toNat < 0x4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e03 h.wide) h 0x2e06 (op2e03 h.wide).step (op2e03 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 0) (0x4) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem step2e06 (h : PrivateCursor code a s 0x2e06) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2f1f else 0x2e0c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e06 h.wide) h (if cond s 2 then 0x2f1f else 0x2e0c)
    (op2e06 h.wide).step (op2e06 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2f1f else pcAt 0x2e0c) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2e0c (h : PrivateCursor code a s 0x2e0c) :
    ∃ t, PrivateCursor code a t 0x2e0f ∧ gpr t = setReg (gpr s) 14 (gpr s 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e0c h.wide) h 0x2e0f (op2e0c h.wide).step (op2e0c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e0f (h : PrivateCursor code a s 0x2e0f) :
    ∃ t, PrivateCursor code a t 0x2e13 ∧ gpr t = setReg (gpr s) 0 ((gpr s 2 + (gpr s 1 <<< (0 : Nat)) + 0x0)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e0f h.wide) h 0x2e13 (op2e0f h.wide).step (op2e0f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e13 (h : PrivateCursor code a s 0x2e13) :
    ∃ t, PrivateCursor code a t 0x2e15 ∧ gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e13 h.wide) h 0x2e15 (op2e13 h.wide).step (op2e13 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e15 (h : PrivateCursor code a s 0x2e15) :
    ∃ t, PrivateCursor code a t 0x2e17 ∧ gpr t = setReg (gpr s) 2 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e15 h.wide) h 0x2e17 (op2e15 h.wide).step (op2e15 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e17 (h : PrivateCursor code a s 0x2e17) :
    ∃ t, PrivateCursor code a t 0x2e1a ∧ gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e17 h.wide) h 0x2e1a (op2e17 h.wide).step (op2e17 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e1a (h : PrivateCursor code a s 0x2e1a) :
    ∃ t, PrivateCursor code a t 0x2e1c ∧ gpr t = setReg (gpr s) 6 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e1a h.wide) h 0x2e1c (op2e1a h.wide).step (op2e1a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step2e1c (h : PrivateCursor code a s 0x2e1c)
    (rd : DataReadable s (gpr s 6 + (gpr s 12 <<< (0 : Nat)) + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2e21 ∧ gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 6 + (gpr s 12 <<< (0 : Nat)) + 0x0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e1c h.wide) h 0x2e21 (op2e1c h.wide).step (op2e1c h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e21 (h : PrivateCursor code a s 0x2e21) :
    ∃ t, PrivateCursor code a t 0x2e23 ∧ gpr t = setReg (gpr s) 6 ((dword s 6 <<< (shiftCount 32 (octet s 1))).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e21 h.wide) h 0x2e23 (op2e21 h.wide).step (op2e21 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e23 (h : PrivateCursor code a s 0x2e23) :
    ∃ t, PrivateCursor code a t 0x2e26 ∧ gpr t = setReg (gpr s) 13 ((dword s 13 ||| dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e23 h.wide) h 0x2e26 (op2e23 h.wide).step (op2e23 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e26 (h : PrivateCursor code a s 0x2e26) :
    ∃ t, PrivateCursor code a t 0x2e2a ∧ gpr t = setReg (gpr s) 1 (gpr s 1 + 0x8) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e26 h.wide) h 0x2e2a (op2e26 h.wide).step (op2e26 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e2a (h : PrivateCursor code a s 0x2e2a) :
    ∃ t, PrivateCursor code a t 0x2e2c ∧ gpr t = setReg (gpr s) 2 ((dword s 2 + 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e2a h.wide) h 0x2e2c (op2e2a h.wide).step (op2e2a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e2c (h : PrivateCursor code a s 0x2e2c) :
    ∃ t, PrivateCursor code a t 0x2e30 ∧
      gpr t = gpr s ∧ cond t 5 = !(gpr s 1 == 0x20) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e2c h.wide) h 0x2e30 (op2e2c h.wide).step (op2e2c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (0x20) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step2e30 (h : PrivateCursor code a s 0x2e30) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2e1a else 0x2e32) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e30 h.wide) h (if cond s 5 then 0x2e1a else 0x2e32)
    (op2e30 h.wide).step (op2e30 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2e1a else pcAt 0x2e32) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2e32 (h : PrivateCursor code a s 0x2e32) :
    ∃ t, PrivateCursor code a t 0x2e35 ∧ gpr t = setReg (gpr s) 3 ((dword s 3 + 0x4).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e32 h.wide) h 0x2e35 (op2e32 h.wide).step (op2e32 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e35 (h : PrivateCursor code a s 0x2e35) :
    ∃ t, PrivateCursor code a t 0x2e38 ∧ gpr t = setReg (gpr s) 1 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e35 h.wide) h 0x2e38 (op2e35 h.wide).step (op2e35 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e38 (h : PrivateCursor code a s 0x2e38) :
    ∃ t, PrivateCursor code a t 0x2e3a ∧ gpr t = setReg (gpr s) 1 ((dword s 1 - dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e38 h.wide) h 0x2e3a (op2e38 h.wide).step (op2e38 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e3a (h : PrivateCursor code a s 0x2e3a) :
    ∃ t, PrivateCursor code a t 0x2e3e ∧ gpr t = setReg (gpr s) 2 (((gpr s 13 + 0xffffffffffffffff).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e3a h.wide) h 0x2e3e (op2e3a h.wide).step (op2e3a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e3e (h : PrivateCursor code a s 0x2e3e) :
    ∃ t, PrivateCursor code a t 0x2e40 ∧
      gpr t = gpr s ∧ cond t 3 = !decide ((dword s 2).toNat < (dword s 1).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e3e h.wide) h 0x2e40 (op2e3e h.wide).step (op2e3e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 2) (dword s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]

theorem step2e40 (h : PrivateCursor code a s 0x2e40) :
    ∃ t, PrivateCursor code a t (if cond s 3 then 0x2f1f else 0x2e46) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e40 h.wide) h (if cond s 3 then 0x2f1f else 0x2e46)
    (op2e40 h.wide).step (op2e40 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 3 then pcAt 0x2f1f else pcAt 0x2e46) = _; cases cond s 3 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2e46 (h : PrivateCursor code a s 0x2e46)
    (rd : DataReadable s (gpr s 0 + 0x0) 4) :
    ∃ t, PrivateCursor code a t 0x2e49 ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((memLoad s.external (gpr s 0 + 0x0) 32).toNat ≤ 0x6) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e46 h.wide) h 0x2e49 (op2e46 h.wide).step (op2e46 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 0 + 0x0) 32) (0x6) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem step2e49 (h : PrivateCursor code a s 0x2e49) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x2e58 else 0x2e4b) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e49 h.wide) h (if cond s 7 then 0x2e58 else 0x2e4b)
    (op2e49 h.wide).step (op2e49 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2e58 else pcAt 0x2e4b) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2e4b (h : PrivateCursor code a s 0x2e4b) :
    ∃ t, PrivateCursor code a t 0x2e52 ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((dword s 13).toNat ≤ 0x10000) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e4b h.wide) h 0x2e52 (op2e4b h.wide).step (op2e4b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 13) (0x10000) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem step2e52 (h : PrivateCursor code a s 0x2e52) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x2f1f else 0x2e58) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e52 h.wide) h (if cond s 7 then 0x2f1f else 0x2e58)
    (op2e52 h.wide).step (op2e52 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x2f1f else pcAt 0x2e58) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2e58 (h : PrivateCursor code a s 0x2e58) :
    ∃ t, PrivateCursor code a t 0x2e5a ∧ gpr t = setReg (gpr s) 7 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e58 h.wide) h 0x2e5a (op2e58 h.wide).step (op2e58 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e5a (h : PrivateCursor code a s 0x2e5a) :
    ∃ t, PrivateCursor code a t 0x2e5d ∧ gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e5a h.wide) h 0x2e5d (op2e5a h.wide).step (op2e5a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2e5d (h : PrivateCursor code a s 0x2e5d) :
    ∃ t, PrivateCursor code a t 0x2e60 ∧ gpr t = setReg (gpr s) 6 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e5d h.wide) h 0x2e60 (op2e5d h.wide).step (op2e5d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem step2e60 [StackModel σ] (h : Binary.Site code s 0x2e60)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2960 (pcAt 0x2e65) :=
  certDirect h w 0x2960 0x2e65 0xfffffafb rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2e65 (h : PrivateCursor code a s 0x2e65) :
    ∃ t, PrivateCursor code a t 0x2e67 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2e65 h.wide) h 0x2e67 (op2e65 h.wide).step (op2e65 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
