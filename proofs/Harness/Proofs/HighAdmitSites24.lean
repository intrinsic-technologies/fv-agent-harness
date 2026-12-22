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
theorem at2402 (h : PrivateCursor code a s 0x2402) :
    ∃ t, PrivateCursor code a t 0x2404 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2402 h.wide) h 0x2404 (op2402 h.wide).step (op2402 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at2404 (h : PrivateCursor code a s 0x2404) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2877 else 0x240a) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2404 h.wide) h (if cond s 4 then 0x2877 else 0x240a)
    (op2404 h.wide).step (op2404 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2877 else pcAt 0x240a) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at240a (h : PrivateCursor code a s 0x240a) :
    ∃ t, PrivateCursor code a t 0x240c ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 3 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned240a h.wide) h 0x240c (op240a h.wide).step (op240a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 3 &&& dword s 3) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at240c (h : PrivateCursor code a s 0x240c) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x27e0 else 0x2412) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned240c h.wide) h (if cond s 4 then 0x27e0 else 0x2412)
    (op240c h.wide).step (op240c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x27e0 else pcAt 0x2412) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at2412 (h : PrivateCursor code a s 0x2412)
    (rd : DataReadable s 0x1003666a0 4) :
    ∃ t, PrivateCursor code a t 0x2419 ∧ gpr t = setReg (gpr s) 13 ((memLoad s.external 0x1003666a0 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2412 h.wide) h 0x2419 (op2412 h.wide).step (op2412 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2419 (h : PrivateCursor code a s 0x2419) :
    ∃ t, PrivateCursor code a t 0x241c ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 14).toNat < (dword s 13).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2419 h.wide) h 0x241c (op2419 h.wide).step (op2419 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 14) (dword s 13) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at241c (h : PrivateCursor code a s 0x241c) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x2422) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned241c h.wide) h (if cond s 2 then 0x2877 else 0x2422)
    (op241c h.wide).step (op241c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x2422) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2422 (h : PrivateCursor code a s 0x2422) :
    ∃ t, PrivateCursor code a t 0x2429 ∧ gpr t = setReg (gpr s) 6 (0x1001666a0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2422 h.wide) h 0x2429 (op2422 h.wide).step (op2422 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2429 (h : PrivateCursor code a s 0x2429) :
    ∃ t, PrivateCursor code a t 0x242c ∧ gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2429 h.wide) h 0x242c (op2429 h.wide).step (op2429 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at242c (h : PrivateCursor code a s 0x242c) :
    ∃ t, PrivateCursor code a t 0x242f ∧ gpr t = setReg (gpr s) 2 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned242c h.wide) h 0x242f (op242c h.wide).step (op242c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at242f [StackModel σ] (h : Binary.Site code s 0x242f)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2434) :=
  certDirect (pin := pinned242f h.wide) h w 0x9e 0x2434 0xffffdc6a rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at2434 (h : PrivateCursor code a s 0x2434) :
    ∃ t, PrivateCursor code a t 0x2436 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2434 h.wide) h 0x2436 (op2434 h.wide).step (op2434 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at2436 (h : PrivateCursor code a s 0x2436) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x243c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2436 h.wide) h (if cond s 5 then 0x2877 else 0x243c)
    (op2436 h.wide).step (op2436 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x243c) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at243c (h : PrivateCursor code a s 0x243c) :
    ∃ t, PrivateCursor code a t 0x243f ∧ gpr t = setReg (gpr s) 0 ((dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned243c h.wide) h 0x243f (op243c h.wide).step (op243c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at243f (h : PrivateCursor code a s 0x243f) :
    ∃ t, PrivateCursor code a t 0x2442 ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned243f h.wide) h 0x2442 (op243f h.wide).step (op243f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2442 (h : PrivateCursor code a s 0x2442) :
    ∃ t, PrivateCursor code a t 0x2445 ∧ gpr t = setReg (gpr s) 15 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2442 h.wide) h 0x2445 (op2442 h.wide).step (op2442 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2445 (h : PrivateCursor code a s 0x2445) :
    ∃ t, PrivateCursor code a t 0x2448 ∧ gpr t = setReg (gpr s) 15 ((dword s 15 - dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2445 h.wide) h 0x2448 (op2445 h.wide).step (op2445 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at2448 (h : PrivateCursor code a s 0x2448)
    (rd : DataReadable s 0x1003666b0 1) :
    ∃ t, PrivateCursor code a t 0x244f ∧
      gpr t = gpr s ∧ cond t 4 = (memLoad s.external 0x1003666b0 8 == 0x0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2448 h.wide) h 0x244f (op2448 h.wide).step (op2448 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external 0x1003666b0 8) (0x0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at244f (h : PrivateCursor code a s 0x244f) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x2864 else 0x2455) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned244f h.wide) h (if cond s 4 then 0x2864 else 0x2455)
    (op244f h.wide).step (op244f h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x2864 else pcAt 0x2455) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2455 (h : PrivateCursor code a s 0x2455) :
    ∃ t, PrivateCursor code a t 0x245c ∧ gpr t = setReg (gpr s) 1 (0x1004666bc) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2455 h.wide) h 0x245c (op2455 h.wide).step (op2455 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at245c (h : PrivateCursor code a s 0x245c) :
    ∃ t, PrivateCursor code a t 0x245e ∧ gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned245c h.wide) h 0x245e (op245c h.wide).step (op245c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem at245e (h : Binary.Site code s 0x245e) (w : DataWritable s (gpr s 5 + 0xffffffffffffffa8) 8) :
    ∃ t, CertPut s t 0x2462 (gpr s 5 + 0xffffffffffffffa8) (gpr s 12) := by
  refine certPutBlock (pin := pinned245e h.wide) (n := 64) h 0x2462 w (gpr s 12)
    (op245e h.wide).step (op245e h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op245e,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op245e,ToolsArgs.certifyAt]) rfl

theorem at2462 (h : PrivateCursor code a s 0x2462)
    (rd : DataReadable s (gpr s 1 + 0xfffffffffffffff4) 4) :
    ∃ t, PrivateCursor code a t 0x2465 ∧ gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 1 + 0xfffffffffffffff4) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2462 h.wide) h 0x2465 (op2462 h.wide).step (op2462 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at2465 (h : PrivateCursor code a s 0x2465)
    (rd : DataReadable s (gpr s 1 + 0xfffffffffffffffc) 4) :
    ∃ t, PrivateCursor code a t 0x2468 ∧ gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 1 + 0xfffffffffffffffc) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2465 h.wide) h 0x2468 (op2465 h.wide).step (op2465 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2468 (h : PrivateCursor code a s 0x2468) :
    ∃ t, PrivateCursor code a t 0x246f ∧ gpr t = setReg (gpr s) 6 (0x1003666b0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2468 h.wide) h 0x246f (op2468 h.wide).step (op2468 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at246f (h : PrivateCursor code a s 0x246f) :
    ∃ t, PrivateCursor code a t 0x2472 ∧ gpr t = setReg (gpr s) 7 (gpr s 7 + gpr s 6) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned246f h.wide) h 0x2472 (op246f h.wide).step (op246f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2472 (h : PrivateCursor code a s 0x2472) :
    ∃ t, PrivateCursor code a t 0x2476 ∧
      gpr t = gpr s ∧ cond t 5 = !(gpr s 0 == 0x7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2472 h.wide) h 0x2476 (op2472 h.wide).step (op2472 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0x7) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at2476 (h : Binary.Site code s 0x2476) (w : DataWritable s (gpr s 5 + 0xffffffffffffffb8) 8) :
    ∃ t, CertPut s t 0x247a (gpr s 5 + 0xffffffffffffffb8) (gpr s 1) := by
  refine certPutBlock (pin := pinned2476 h.wide) (n := 64) h 0x247a w (gpr s 1)
    (op2476 h.wide).step (op2476 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op2476,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op2476,ToolsArgs.certifyAt]) rfl

theorem at247a (h : Binary.Site code s 0x247a) (w : DataWritable s (gpr s 5 + 0xffffffffffffffb0) 8) :
    ∃ t, CertPut s t 0x247e (gpr s 5 + 0xffffffffffffffb0) (gpr s 2) := by
  refine certPutBlock (pin := pinned247a h.wide) (n := 64) h 0x247e w (gpr s 2)
    (op247a h.wide).step (op247a h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op247a,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op247a,ToolsArgs.certifyAt]) rfl

theorem at247e (h : Binary.Site code s 0x247e) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc0) 8) :
    ∃ t, CertPut s t 0x2482 (gpr s 5 + 0xffffffffffffffc0) (gpr s 7) := by
  refine certPutBlock (pin := pinned247e h.wide) (n := 64) h 0x2482 w (gpr s 7)
    (op247e h.wide).step (op247e h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op247e,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op247e,ToolsArgs.certifyAt]) rfl

theorem at2482 (h : PrivateCursor code a s 0x2482) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2524 else 0x2488) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2482 h.wide) h (if cond s 5 then 0x2524 else 0x2488)
    (op2482 h.wide).step (op2482 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2524 else pcAt 0x2488) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2488 (h : PrivateCursor code a s 0x2488) :
    ∃ t, PrivateCursor code a t 0x248c ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 15).toNat < 0x4e) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2488 h.wide) h 0x248c (op2488 h.wide).step (op2488 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (0x4e) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at248c (h : PrivateCursor code a s 0x248c) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2877 else 0x2492) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned248c h.wide) h (if cond s 2 then 0x2877 else 0x2492)
    (op248c h.wide).step (op248c h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2877 else pcAt 0x2492) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at2492 (h : PrivateCursor code a s 0x2492) :
    ∃ t, PrivateCursor code a t 0x2497 ∧ gpr t = setReg (gpr s) 2 (0x4e) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2492 h.wide) h 0x2497 (op2492 h.wide).step (op2492 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at2497 (h : PrivateCursor code a s 0x2497) :
    ∃ t, PrivateCursor code a t 0x249a ∧ gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2497 h.wide) h 0x249a (op2497 h.wide).step (op2497 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at249a (h : PrivateCursor code a s 0x249a) :
    ∃ t, PrivateCursor code a t 0x24a1 ∧ gpr t = setReg (gpr s) 6 (0x100027231) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned249a h.wide) h 0x24a1 (op249a h.wide).step (op249a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at24a1 [StackModel σ] (h : Binary.Site code s 0x24a1)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x24a6) :=
  certDirect (pin := pinned24a1 h.wide) h w 0x9e 0x24a6 0xffffdbf8 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at24a6 (h : PrivateCursor code a s 0x24a6) :
    ∃ t, PrivateCursor code a t 0x24a8 ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24a6 h.wide) h 0x24a8 (op24a6 h.wide).step (op24a6 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

theorem at24a8 (h : PrivateCursor code a s 0x24a8) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2877 else 0x24ae) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24a8 h.wide) h (if cond s 5 then 0x2877 else 0x24ae)
    (op24a8 h.wide).step (op24a8 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2877 else pcAt 0x24ae) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at24ae (h : PrivateCursor code a s 0x24ae) :
    ∃ t, PrivateCursor code a t 0x24b2 ∧ gpr t = setReg (gpr s) 13 (gpr s 13 + 0x4e) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24ae h.wide) h 0x24b2 (op24ae h.wide).step (op24ae h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

theorem at24b2 (h : Binary.Site code s 0x24b2) (w : DataWritable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, CertPut s t 0x24b6 (gpr s 5 + 0xffffffffffffffc8) (gpr s 13) := by
  refine certPutBlock (pin := pinned24b2 h.wide) (n := 64) h 0x24b6 w (gpr s 13)
    (op24b2 h.wide).step (op24b2 h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op24b2,ToolsArgs.certifyAt,movM64R64Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op24b2,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem at24b6 (h : PrivateCursor code a s 0x24b6) :
    ∃ t, PrivateCursor code a t 0x24ba ∧ gpr t = setReg (gpr s) 15 ((dword s 15 + 0xffffffb2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24b6 h.wide) h 0x24ba (op24b6 h.wide).step (op24b6 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem at24ba (h : Binary.Site code s 0x24ba) (w : DataWritable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, CertPut s t 0x24be (gpr s 5 + 0xffffffffffffffd0) (dword s 15) := by
  refine certPutBlock (pin := pinned24ba h.wide) (n := 32) h 0x24be w (dword s 15)
    (op24ba h.wide).step (op24ba h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op24ba,ToolsArgs.certifyAt,movM32R32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op24ba,ToolsArgs.certifyAt]) rfl

theorem at24be (h : PrivateCursor code a s 0x24be)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffb8) 8) :
    ∃ t, PrivateCursor code a t 0x24c2 ∧ gpr t = setReg (gpr s) 0 (memLoad s.external (gpr s 5 + 0xffffffffffffffb8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24be h.wide) h 0x24c2 (op24be h.wide).step (op24be h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at24c2 (h : PrivateCursor code a s 0x24c2)
    (rd : DataReadable s (gpr s 0 + 0x0) 4) :
    ∃ t, PrivateCursor code a t 0x24c4 ∧ gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 0 + 0x0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24c2 h.wide) h 0x24c4 (op24c2 h.wide).step (op24c2 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at24c4 (h : PrivateCursor code a s 0x24c4) :
    ∃ t, PrivateCursor code a t 0x24c8 ∧ gpr t = setReg (gpr s) 7 ((gpr s 5 + 0xffffffffffffffc8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24c4 h.wide) h 0x24c8 (op24c4 h.wide).step (op24c4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at24c8 (h : PrivateCursor code a s 0x24c8)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc0) 8) :
    ∃ t, PrivateCursor code a t 0x24cc ∧ gpr t = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + 0xffffffffffffffc0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24c8 h.wide) h 0x24cc (op24c8 h.wide).step (op24c8 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at24cc [StackModel σ] (h : Binary.Site code s 0x24cc)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2f5a (pcAt 0x24d1) :=
  certDirect (pin := pinned24cc h.wide) h w 0x2f5a 0x24d1 0xa89 rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem at24d1 (h : PrivateCursor code a s 0x24d1) :
    ∃ t, PrivateCursor code a t 0x24d4 ∧ gpr t = setReg (gpr s) 13 ((dword s 13 ^^^ dword s 13).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24d1 h.wide) h 0x24d4 (op24d1 h.wide).step (op24d1 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at24d4 (h : PrivateCursor code a s 0x24d4) :
    ∃ t, PrivateCursor code a t 0x24d6 ∧
      gpr t = gpr s ∧ cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24d4 h.wide) h 0x24d6 (op24d4 h.wide).step (op24d4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at24d6 (h : PrivateCursor code a s 0x24d6) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x287a else 0x24dc) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24d6 h.wide) h (if cond s 4 then 0x287a else 0x24dc)
    (op24d6 h.wide).step (op24d6 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x287a else pcAt 0x24dc) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at24dc (h : PrivateCursor code a s 0x24dc)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffd0) 4) :
    ∃ t, PrivateCursor code a t 0x24e0 ∧ gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 5 + 0xffffffffffffffd0) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24dc h.wide) h 0x24e0 (op24dc h.wide).step (op24dc h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at24e0 (h : PrivateCursor code a s 0x24e0) :
    ∃ t, PrivateCursor code a t 0x24e5 ∧ gpr t = setReg (gpr s) 2 (0x0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24e0 h.wide) h 0x24e5 (op24e0 h.wide).step (op24e0 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at24e5 (h : PrivateCursor code a s 0x24e5) :
    ∃ t, PrivateCursor code a t 0x24e9 ∧
      gpr t = gpr s ∧ cond t 2 = decide ((dword s 15).toNat < 0x3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24e5 h.wide) h 0x24e9 (op24e5 h.wide).step (op24e5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 15) (0x3) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]; rfl

theorem at24e9 (h : PrivateCursor code a s 0x24e9) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x287c else 0x24ef) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24e9 h.wide) h (if cond s 2 then 0x287c else 0x24ef)
    (op24e9 h.wide).step (op24e9 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x287c else pcAt 0x24ef) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem at24ef (h : PrivateCursor code a s 0x24ef)
    (rd : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8) :
    ∃ t, PrivateCursor code a t 0x24f3 ∧ gpr t = setReg (gpr s) 13 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24ef h.wide) h 0x24f3 (op24ef h.wide).step (op24ef h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at24f3 (h : PrivateCursor code a s 0x24f3) :
    ∃ t, PrivateCursor code a t 0x24f8 ∧ gpr t = setReg (gpr s) 2 (0x3) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24f3 h.wide) h 0x24f8 (op24f3 h.wide).step (op24f3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at24f8 (h : PrivateCursor code a s 0x24f8) :
    ∃ t, PrivateCursor code a t 0x24fb ∧ gpr t = setReg (gpr s) 7 (gpr s 13) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24f8 h.wide) h 0x24fb (op24f8 h.wide).step (op24f8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at24fb (h : PrivateCursor code a s 0x24fb) :
    ∃ t, PrivateCursor code a t 0x2502 ∧ gpr t = setReg (gpr s) 6 (0x10002720c) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned24fb h.wide) h 0x2502 (op24fb h.wide).step (op24fb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
