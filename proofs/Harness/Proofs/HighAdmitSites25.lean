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

theorem at2502 [StackModel σ] (h : Binary.Site code s 0x2502)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2507) :=
  certDirect (pin := pinned2502 h.wide) h w 0x9e 0x2507 0xffffdb97 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2507 (h : PrivateCursor code a s 0x2507) :
    ∃ t, PrivateCursor code a t 0x2509 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2507 h.wide) h 0x2509 (op2507 h.wide).step (op2507 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at2509 (h : PrivateCursor code a s 0x2509) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x250f) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2509 h.wide) h (if cond s 5 then 0x2877 else 0x250f)
    (op2509 h.wide).step (op2509 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x250f) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at250f (h : PrivateCursor code a s 0x250f) :
    ∃ t, PrivateCursor code a t 0x2513 ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + 0x3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned250f h.wide) h 0x2513 (op250f h.wide).step (op250f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem at2513 (h : Binary.Site code s 0x2513) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertPut s t 0x2517 (gpr s 5 + 0xffffffffffffffc8) (gpr s 13) := by
  refine certPutBlock (pin := pinned2513 h.wide) (n := 64) h 0x2517 w (gpr s 13)
    (op2513 h.wide).step (op2513 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2513,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2513,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2517 (h : PrivateCursor code a s 0x2517) :
    ∃ t, PrivateCursor code a t 0x251b ∧ gpr t = setReg (gpr s) 15 ((dword s 15 + 0xfffffffd).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2517 h.wide) h 0x251b (op2517 h.wide).step (op2517 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at251b (h : Binary.Site code s 0x251b) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, CertPut s t 0x251f (gpr s 5 + 0xffffffffffffffd0) (dword s 15) := by
  refine certPutBlock (pin := pinned251b h.wide) (n := 32) h 0x251f w (dword s 15)
    (op251b h.wide).step (op251b h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op251b,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op251b,ToolsArgs.certifyAt]) rfl

theorem at251f [StackModel σ] (h : PrivateCursor code a s 0x251f) :
    ∃ t, PrivateCursor code a t 0x27bc ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned251f h.wide) h 0x27bc (op251f h.wide).step (op251f h.wide).writes
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2524 (h : PrivateCursor code a s 0x2524) :
    ∃ t, PrivateCursor code a t 0x2528 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 15).toNat < 0x23) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2524 h.wide) h 0x2528 (op2524 h.wide).step (op2524 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (0x23) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at2528 (h : PrivateCursor code a s 0x2528) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x252e) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2528 h.wide) h (if cond s 2 then 0x2877 else 0x252e)
    (op2528 h.wide).step (op2528 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x252e) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at252e (h : PrivateCursor code a s 0x252e)
    (rd : DataReadable s (gpr s 1 + 0xfffffffffffffff8) 4) :
    ∃ t, PrivateCursor code a t 0x2532 ∧ gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 1 + 0xfffffffffffffff8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned252e h.wide) h 0x2532 (op252e h.wide).step (op252e h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2532 (h : PrivateCursor code a s 0x2532) :
    ∃ t, PrivateCursor code a t 0x2539 ∧ gpr t = setReg (gpr s) 1 (0x10002e040) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2532 h.wide) h 0x2539 (op2532 h.wide).step (op2532 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem at2539 (h : PrivateCursor code a s 0x2539)
    (rd : DataReadable s (gpr s 1 + (gpr s 0 <<< (3 : Nat)) + 0x0) 8) :
    ∃ t, PrivateCursor code a t 0x253d ∧ gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 1 + (gpr s 0 <<< (3 : Nat)) + 0x0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2539 h.wide) h 0x253d (op2539 h.wide).step (op2539 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at253d (h : Binary.Site code s 0x253d) (w : DataWritable s (gpr s 5 + 0xffffffffffffff90) 8) :
    ∃ t, CertPut s t 0x2541 (gpr s 5 + 0xffffffffffffff90) (gpr s 0) := by
  refine certPutBlock (pin := pinned253d h.wide) (n := 64) h 0x2541 w (gpr s 0)
    (op253d h.wide).step (op253d h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op253d,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op253d,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2541 (h : PrivateCursor code a s 0x2541) :
    ∃ t, PrivateCursor code a t 0x2546 ∧ gpr t = setReg (gpr s) 2 (0x23) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2541 h.wide) h 0x2546 (op2541 h.wide).step (op2541 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2546 (h : PrivateCursor code a s 0x2546) :
    ∃ t, PrivateCursor code a t 0x2549 ∧ gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2546 h.wide) h 0x2549 (op2546 h.wide).step (op2546 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2549 (h : PrivateCursor code a s 0x2549) :
    ∃ t, PrivateCursor code a t 0x2550 ∧ gpr t = setReg (gpr s) 6 (0x100027128) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2549 h.wide) h 0x2550 (op2549 h.wide).step (op2549 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at2550 [StackModel σ] (h : Binary.Site code s 0x2550)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2555) :=
  certDirect (pin := pinned2550 h.wide) h w 0x9e 0x2555 0xffffdb49 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2555 (h : PrivateCursor code a s 0x2555) :
    ∃ t, PrivateCursor code a t 0x2557 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2555 h.wide) h 0x2557 (op2555 h.wide).step (op2555 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at2557 (h : PrivateCursor code a s 0x2557) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x255d) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2557 h.wide) h (if cond s 5 then 0x2877 else 0x255d)
    (op2557 h.wide).step (op2557 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x255d) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at255d (h : PrivateCursor code a s 0x255d) :
    ∃ t, PrivateCursor code a t 0x2560 ∧ gpr t = setReg (gpr s) 0 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned255d h.wide) h 0x2560 (op255d h.wide).step (op255d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2560 (h : PrivateCursor code a s 0x2560) :
    ∃ t, PrivateCursor code a t 0x2564 ∧ gpr t = setReg (gpr s) 0 (gpr s 0 <<< (0x6 : Nat)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2560 h.wide) h 0x2564 (op2560 h.wide).step (op2560 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2564 (h : PrivateCursor code a s 0x2564) :
    ∃ t, PrivateCursor code a t 0x256b ∧ gpr t = setReg (gpr s) 1 (0x100866740) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2564 h.wide) h 0x256b (op2564 h.wide).step (op2564 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at256b (h : PrivateCursor code a s 0x256b) :
    ∃ t, PrivateCursor code a t 0x256f ∧ gpr t = setReg (gpr s) 2 ((gpr s 1 + (gpr s 12 <<< (0 : Nat)) + 0x0)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned256b h.wide) h 0x256f (op256b h.wide).step (op256b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at256f (h : PrivateCursor code a s 0x256f) :
    ∃ t, PrivateCursor code a t 0x2572 ∧ gpr t = setReg (gpr s) 2 (gpr s 2 + gpr s 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned256f h.wide) h 0x2572 (op256f h.wide).step (op256f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2572 (h : PrivateCursor code a s 0x2572) :
    ∃ t, PrivateCursor code a t 0x2576 ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + 0x23) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2572 h.wide) h 0x2576 (op2572 h.wide).step (op2572 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem at2576 (h : Binary.Site code s 0x2576) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertPut s t 0x257a (gpr s 5 + 0xffffffffffffffc8) (gpr s 13) := by
  refine certPutBlock (pin := pinned2576 h.wide) (n := 64) h 0x257a w (gpr s 13)
    (op2576 h.wide).step (op2576 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2576,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2576,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at257a (h : PrivateCursor code a s 0x257a) :
    ∃ t, PrivateCursor code a t 0x257e ∧ gpr t = setReg (gpr s) 15 ((dword s 15 + 0xffffffdd).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned257a h.wide) h 0x257e (op257a h.wide).step (op257a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at257e (h : Binary.Site code s 0x257e) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, CertPut s t 0x2582 (gpr s 5 + 0xffffffffffffffd0) (dword s 15) := by
  refine certPutBlock (pin := pinned257e h.wide) (n := 32) h 0x2582 w (dword s 15)
    (op257e h.wide).step (op257e h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op257e,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op257e,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at2582 (h : PrivateCursor code a s 0x2582) :
    ∃ t, PrivateCursor code a t 0x2585 ∧ gpr t = setReg (gpr s) 0 (gpr s 0 + gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2582 h.wide) h 0x2585 (op2582 h.wide).step (op2582 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2585 (h : PrivateCursor code a s 0x2585) :
    ∃ t, PrivateCursor code a t 0x2589 ∧ gpr t = setReg (gpr s) 15 ((gpr s 1 + (gpr s 0 <<< (0 : Nat)) + 0x0)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2585 h.wide) h 0x2589 (op2585 h.wide).step (op2585 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2589 (h : PrivateCursor code a s 0x2589) :
    ∃ t, PrivateCursor code a t 0x258c ∧ gpr t = setReg (gpr s) 15 (gpr s 15 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2589 h.wide) h 0x258c (op2589 h.wide).step (op2589 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at258c (h : Binary.Site code s 0x258c) (w : DataWritable s (gpr s 5 + 0xffffffffffffff98) 8) :
    ∃ t, CertPut s t 0x2590 (gpr s 5 + 0xffffffffffffff98) (gpr s 2) := by
  refine certPutBlock (pin := pinned258c h.wide) (n := 64) h 0x2590 w (gpr s 2)
    (op258c h.wide).step (op258c h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op258c,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op258c,ToolsArgs.certifyAt]) rfl

theorem at2590 (h : PrivateCursor code a s 0x2590)
    (rd : DataReadable s (gpr s 2 + 0x0) 1) :
    ∃ t, PrivateCursor code a t 0x2593 ∧ gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 2 + 0x0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2590 h.wide) h 0x2593 (op2590 h.wide).step (op2590 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2593 (h : PrivateCursor code a s 0x2593) :
    ∃ t, PrivateCursor code a t 0x2597 ∧ gpr t = setReg (gpr s) 7 ((gpr s 5 + 0xffffffffffffffc8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2593 h.wide) h 0x2597 (op2593 h.wide).step (op2593 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2597 (h : PrivateCursor code a s 0x2597) :
    ∃ t, PrivateCursor code a t 0x259a ∧ gpr t = setReg (gpr s) 6 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2597 h.wide) h 0x259a (op2597 h.wide).step (op2597 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at259a [StackModel σ] (h : Binary.Site code s 0x259a)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2f5a (pcAt 0x259f) :=
  certDirect (pin := pinned259a h.wide) h w 0x2f5a 0x259f 0x9bb rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at259f (h : PrivateCursor code a s 0x259f) :
    ∃ t, PrivateCursor code a t 0x25a1 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned259f h.wide) h 0x25a1 (op259f h.wide).step (op259f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at25a1 (h : PrivateCursor code a s 0x25a1) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2877 else 0x25a7) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25a1 h.wide) h (if cond s 4 then 0x2877 else 0x25a7)
    (op25a1 h.wide).step (op25a1 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2877 else pcAt 0x25a7) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at25a7 (h : PrivateCursor code a s 0x25a7)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, PrivateCursor code a t 0x25ab ∧ gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 5 + 0xffffffffffffffd0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25a7 h.wide) h 0x25ab (op25a7 h.wide).step (op25a7 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at25ab (h : PrivateCursor code a s 0x25ab) :
    ∃ t, PrivateCursor code a t 0x25af ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 12).toNat < 0x9) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25ab h.wide) h 0x25af (op25ab h.wide).step (op25ab h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) (0x9) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at25af (h : PrivateCursor code a s 0x25af) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x25b5) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25af h.wide) h (if cond s 2 then 0x2877 else 0x25b5)
    (op25af h.wide).step (op25af h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x25b5) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at25b5 (h : PrivateCursor code a s 0x25b5)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, PrivateCursor code a t 0x25b9 ∧ gpr t = setReg (gpr s) 13 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25b5 h.wide) h 0x25b9 (op25b5 h.wide).step (op25b5 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at25b9 (h : PrivateCursor code a s 0x25b9) :
    ∃ t, PrivateCursor code a t 0x25be ∧ gpr t = setReg (gpr s) 2 (0x9) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25b9 h.wide) h 0x25be (op25b9 h.wide).step (op25b9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at25be (h : PrivateCursor code a s 0x25be) :
    ∃ t, PrivateCursor code a t 0x25c1 ∧ gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25be h.wide) h 0x25c1 (op25be h.wide).step (op25be h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at25c1 (h : PrivateCursor code a s 0x25c1) :
    ∃ t, PrivateCursor code a t 0x25c8 ∧ gpr t = setReg (gpr s) 6 (0x10002714c) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25c1 h.wide) h 0x25c8 (op25c1 h.wide).step (op25c1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at25c8 [StackModel σ] (h : Binary.Site code s 0x25c8)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x25cd) :=
  certDirect (pin := pinned25c8 h.wide) h w 0x9e 0x25cd 0xffffdad1 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at25cd (h : PrivateCursor code a s 0x25cd) :
    ∃ t, PrivateCursor code a t 0x25cf ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25cd h.wide) h 0x25cf (op25cd h.wide).step (op25cd h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at25cf (h : PrivateCursor code a s 0x25cf) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x25d5) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25cf h.wide) h (if cond s 5 then 0x2877 else 0x25d5)
    (op25cf h.wide).step (op25cf h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x25d5) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at25d5 (h : Binary.Site code s 0x25d5) (w : DataWritable s (gpr s 5 + 0xffffffffffffffa0) 8) :
    ∃ t, CertPut s t 0x25d9 (gpr s 5 + 0xffffffffffffffa0) (gpr s 15) := by
  refine certPutBlock (pin := pinned25d5 h.wide) (n := 64) h 0x25d9 w (gpr s 15)
    (op25d5 h.wide).step (op25d5 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op25d5,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op25d5,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at25d9 (h : PrivateCursor code a s 0x25d9) :
    ∃ t, PrivateCursor code a t 0x25dd ∧ gpr t = setReg (gpr s) 12 ((dword s 12 + 0xfffffff7).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25d9 h.wide) h 0x25dd (op25d9 h.wide).step (op25d9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at25dd (h : PrivateCursor code a s 0x25dd)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffff90) 8) :
    ∃ t, PrivateCursor code a t 0x25e1 ∧ gpr t = setReg (gpr s) 15 (memLoad s.external (gpr s 5 + 0xffffffffffffff90) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25dd h.wide) h 0x25e1 (op25dd h.wide).step (op25dd h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at25e1 (h : PrivateCursor code a s 0x25e1) :
    ∃ t, PrivateCursor code a t 0x25e4 ∧ gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25e1 h.wide) h 0x25e4 (op25e1 h.wide).step (op25e1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at25e4 [StackModel σ] (h : Binary.Site code s 0x25e4)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0xc8 (pcAt 0x25e9) :=
  certDirect (pin := pinned25e4 h.wide) h w 0xc8 0x25e9 0xffffdadf rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at25e9 (h : PrivateCursor code a s 0x25e9) :
    ∃ t, PrivateCursor code a t 0x25ec ∧
      gpr t = setReg (gpr s) 12 ((dword s 12 - dword s 0).setWidth 64) ∧
      cond t 2 = decide ((dword s 12).toNat < (dword s 0).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25e9 h.wide) h 0x25ec
    (op25e9 h.wide).step (op25e9 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 12) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 12) (dword s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at25ec (h : PrivateCursor code a s 0x25ec) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x25f2) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25ec h.wide) h (if cond s 2 then 0x2877 else 0x25f2)
    (op25ec h.wide).step (op25ec h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x25f2) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at25f2 (h : PrivateCursor code a s 0x25f2) :
    ∃ t, PrivateCursor code a t 0x25f6 ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + 0x9) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25f2 h.wide) h 0x25f6 (op25f2 h.wide).step (op25f2 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at25f6 (h : PrivateCursor code a s 0x25f6) :
    ∃ t, PrivateCursor code a t 0x25f8 ∧ gpr t = setReg (gpr s) 0 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25f6 h.wide) h 0x25f8 (op25f6 h.wide).step (op25f6 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at25f8 (h : PrivateCursor code a s 0x25f8) :
    ∃ t, PrivateCursor code a t 0x25fb ∧ gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25f8 h.wide) h 0x25fb (op25f8 h.wide).step (op25f8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at25fb (h : PrivateCursor code a s 0x25fb) :
    ∃ t, PrivateCursor code a t 0x25fe ∧ gpr t = setReg (gpr s) 6 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25fb h.wide) h 0x25fe (op25fb h.wide).step (op25fb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at25fe (h : PrivateCursor code a s 0x25fe) :
    ∃ t, PrivateCursor code a t 0x2601 ∧ gpr t = setReg (gpr s) 15 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned25fe h.wide) h 0x2601 (op25fe h.wide).step (op25fe h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
