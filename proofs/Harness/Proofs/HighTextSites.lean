import Harness.Proofs.HighTextSpec
import Harness.Proofs.HighAdmitProtectedOps

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Text.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller.UTF8
open JobChannel.Controller (word word32 octet_wide natWord32 widen32 shrink32)
open History.Machine (PrivateCursor privateExec)
open _root_.JobChannel.Harness
open Ops Ulib

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem step2960 (h : PrivateCursor code origin s 0x2960) :
    ∃ t, PrivateCursor code origin t 0x2962 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 6 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2960 h.wide) h 0x2962
    (op2960 h.wide).step (op2960 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 6 &&& dword s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem step2962 [DataModel σ] (h : PrivateCursor code origin s 0x2962) :
    ∃ t, PrivateCursor code origin t (if cond s 4 then 0x2a14 else 0x2968) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2962 h.wide) h (if cond s 4 then 0x2a14 else 0x2968)
    (op2962 h.wide).step (op2962 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x2a14 else pcAt 0x2968) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step2969 (h : PrivateCursor code origin s 0x2969) :
    ∃ t, PrivateCursor code origin t 0x296c ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2969 h.wide) h 0x296c
    (op2969 h.wide).step (op2969 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem step296c (h : PrivateCursor code origin s 0x296c) :
    ∃ t, PrivateCursor code origin t 0x2971 ∧
      gpr t = setReg (gpr s) 1 0x1 := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned296c h.wide) h 0x2971
    (op296c h.wide).step (op296c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem step2971 (h : PrivateCursor code origin s 0x2971) :
    ∃ t, PrivateCursor code origin t 0x2973 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2971 h.wide) h 0x2973
    (op2971 h.wide).step (op2971 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem step2973 [DataModel σ] (h : PrivateCursor code origin s 0x2973)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, PrivateCursor code origin t 0x2977 ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external (gpr s 7 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2973 h.wide) h 0x2977
    (op2973 h.wide).step (op2973 h.wide).writes
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem step2977 (h : PrivateCursor code origin s 0x2977) :
    ∃ t, PrivateCursor code origin t 0x297a ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 8 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2977 h.wide) h 0x297a
    (op2977 h.wide).step (op2977 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 8 &&& dword s 8) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem step297a [DataModel σ] (h : PrivateCursor code origin s 0x297a) :
    ∃ t, PrivateCursor code origin t (if cond s 4 then 0x2a12 else 0x2980) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned297a h.wide) h (if cond s 4 then 0x2a12 else 0x2980)
    (op297a h.wide).step (op297a h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x2a12 else pcAt 0x2980) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step2980 (h : PrivateCursor code origin s 0x2980) :
    ∃ t, PrivateCursor code origin t 0x2983 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2980 h.wide) h 0x2983
    (op2980 h.wide).step (op2980 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step2983 (h : PrivateCursor code origin s 0x2983) :
    ∃ t, PrivateCursor code origin t 0x2985 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 - 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2983 h.wide) h 0x2985
    (op2983 h.wide).step (op2983 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem step2985 (h : PrivateCursor code origin s 0x2985) :
    ∃ t, PrivateCursor code origin t 0x2988 ∧
      gpr t = gpr s ∧
      cond t 9 = !(octet s 8).msb := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2985 h.wide) h 0x2988
    (op2985 h.wide).step (op2985 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = (octet s 8 &&& octet s 8).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_9,z,BitVec.and_self]

theorem step2988 [DataModel σ] (h : PrivateCursor code origin s 0x2988) :
    ∃ t, PrivateCursor code origin t (if cond s 9 then 0x2a05 else 0x298a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2988 h.wide) h (if cond s 9 then 0x2a05 else 0x298a)
    (op2988 h.wide).step (op2988 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 9 then pcAt 0x2a05 else pcAt 0x298a) = _; cases cond s 9 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step298a (h : PrivateCursor code origin s 0x298a) :
    ∃ t, PrivateCursor code origin t 0x298e ∧
      gpr t = setReg (gpr s) 2 ((((gpr s 8 + 11).setWidth 32)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned298a h.wide) h 0x298e
    (op298a h.wide).step (op298a h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step298e (h : PrivateCursor code origin s 0x298e) :
    ∃ t, PrivateCursor code origin t 0x2991 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 2).toNat < 0xcd) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned298e h.wide) h 0x2991
    (op298e h.wide).step (op298e h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 2) 0xcd := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem step2991 [DataModel σ] (h : PrivateCursor code origin s 0x2991) :
    ∃ t, PrivateCursor code origin t (if cond s 2 then 0x2a12 else 0x2993) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2991 h.wide) h (if cond s 2 then 0x2a12 else 0x2993)
    (op2991 h.wide).step (op2991 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x2a12 else pcAt 0x2993) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step2993 (h : PrivateCursor code origin s 0x2993) :
    ∃ t, PrivateCursor code origin t 0x2997 ∧
      gpr t = gpr s ∧
      (CoreTransfer.status t).CF = decide ((octet s 8).toNat < 0xf0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2993 h.wide) h 0x2997
    (op2993 h.wide).step (op2993 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 8) 0xf0 := sameFlags e.flags
    rw [f,Refine.cmpSpec_CF]
    rfl

theorem step2997 (h : PrivateCursor code origin s 0x2997) :
    ∃ t, PrivateCursor code origin t 0x299c ∧
      gpr t = setReg (gpr s) 2 0x3 ∧
      CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2997 h.wide) h 0x299c
    (op2997 h.wide).step (op2997 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  · exact e.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl

theorem step299c (h : PrivateCursor code origin s 0x299c) :
    ∃ t, PrivateCursor code origin t 0x299f ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - (0 + BitVec.ofNat 32 (CoreTransfer.status s).CF.toNat)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned299c h.wide) h 0x299f
    (op299c h.wide).step (op299c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem step299f (h : PrivateCursor code origin s 0x299f) :
    ∃ t, PrivateCursor code origin t 0x29a3 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((octet s 8).toNat < 0xe0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned299f h.wide) h 0x29a3
    (op299f h.wide).step (op299f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 8) 0xe0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem step29a3 (h : PrivateCursor code origin s 0x29a3) :
    ∃ t, PrivateCursor code origin t 0x29a6 ∧
      gpr t = setReg (gpr s) 2 ((if cond s 2 then dword s 1 else dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29a3 h.wide) h 0x29a6
    (op29a3 h.wide).step (op29a3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step29a6 (h : PrivateCursor code origin s 0x29a6) :
    ∃ t, PrivateCursor code origin t 0x29a8 ∧
      gpr t = setReg (gpr s) 6 ((dword s 6 - dword s 2).setWidth 64) ∧
      cond t 2 = decide ((dword s 6).toNat < (dword s 2).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29a6 h.wide) h 0x29a8
    (op29a6 h.wide).step (op29a6 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 6) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 6) (dword s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem step29a8 [DataModel σ] (h : PrivateCursor code origin s 0x29a8) :
    ∃ t, PrivateCursor code origin t (if cond s 2 then 0x2a12 else 0x29aa) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29a8 h.wide) h (if cond s 2 then 0x2a12 else 0x29aa)
    (op29a8 h.wide).step (op29a8 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x2a12 else pcAt 0x29aa) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29aa (h : PrivateCursor code origin s 0x29aa) :
    ∃ t, PrivateCursor code origin t 0x29b1 ∧
      gpr t = gpr s ∧
      cond t 15 = !decide ((dword s 8).toInt ≤ 0xef) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29aa h.wide) h 0x29b1
    (op29aa h.wide).step (op29aa h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) 0xef := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_15,f,cmpSpec_ZF,Refine.cmpSpec_lt,Refine.beq_or_toInt_lt]
    rfl

theorem step29b1 [DataModel σ] (h : PrivateCursor code origin s 0x29b1) :
    ∃ t, PrivateCursor code origin t (if cond s 15 then 0x29cc else 0x29b3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29b1 h.wide) h (if cond s 15 then 0x29cc else 0x29b3)
    (op29b1 h.wide).step (op29b1 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 15 then pcAt 0x29cc else pcAt 0x29b3) = _; cases cond s 15 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29b3 (h : PrivateCursor code origin s 0x29b3) :
    ∃ t, PrivateCursor code origin t 0x29ba ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 8) == 0xe0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29b3 h.wide) h 0x29ba
    (op29b3 h.wide).step (op29b3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) 0xe0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step29ba [DataModel σ] (h : PrivateCursor code origin s 0x29ba) :
    ∃ t, PrivateCursor code origin t (if cond s 4 then 0x29e5 else 0x29bc) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29ba h.wide) h (if cond s 4 then 0x29e5 else 0x29bc)
    (op29ba h.wide).step (op29ba h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x29e5 else pcAt 0x29bc) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29bc (h : PrivateCursor code origin s 0x29bc) :
    ∃ t, PrivateCursor code origin t 0x29c3 ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 8) == 0xed) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29bc h.wide) h 0x29c3
    (op29bc h.wide).step (op29bc h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) 0xed := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step29c3 [DataModel σ] (h : PrivateCursor code origin s 0x29c3) :
    ∃ t, PrivateCursor code origin t (if cond s 5 then 0x29f1 else 0x29c5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29c3 h.wide) h (if cond s 5 then 0x29f1 else 0x29c5)
    (op29c3 h.wide).step (op29c3 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x29f1 else pcAt 0x29c5) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29c5 [DataModel σ] (h : PrivateCursor code origin s 0x29c5)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, PrivateCursor code origin t 0x29c8 ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((memLoad s.external (gpr s 7 + 0) 8).toNat ≤ 0x9f) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29c5 h.wide) h 0x29c8
    (op29c5 h.wide).step (op29c5 h.wide).writes
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 8) 0x9f := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem step29c8 [DataModel σ] (h : PrivateCursor code origin s 0x29c8) :
    ∃ t, PrivateCursor code origin t (if cond s 6 then 0x29f1 else 0x29ca) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29c8 h.wide) h (if cond s 6 then 0x29f1 else 0x29ca)
    (op29c8 h.wide).step (op29c8 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 6 then pcAt 0x29f1 else pcAt 0x29ca) = _; cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29ca [DataModel σ] [StackModel σ] (h : PrivateCursor code origin s 0x29ca) :
    ∃ t, PrivateCursor code origin t 0x2a12 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29ca h.wide) h 0x2a12
    (op29ca h.wide).step (op29ca h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29cc (h : PrivateCursor code origin s 0x29cc) :
    ∃ t, PrivateCursor code origin t 0x29d3 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 8) == 0xf0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29cc h.wide) h 0x29d3
    (op29cc h.wide).step (op29cc h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) 0xf0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem step29d3 [DataModel σ] (h : PrivateCursor code origin s 0x29d3) :
    ∃ t, PrivateCursor code origin t (if cond s 4 then 0x29ec else 0x29d5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29d3 h.wide) h (if cond s 4 then 0x29ec else 0x29d5)
    (op29d3 h.wide).step (op29d3 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x29ec else pcAt 0x29d5) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29d5 (h : PrivateCursor code origin s 0x29d5) :
    ∃ t, PrivateCursor code origin t 0x29dc ∧
      gpr t = gpr s ∧
      cond t 5 = !((dword s 8) == 0xf4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29d5 h.wide) h 0x29dc
    (op29d5 h.wide).step (op29d5 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 8) 0xf4 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step29dc [DataModel σ] (h : PrivateCursor code origin s 0x29dc) :
    ∃ t, PrivateCursor code origin t (if cond s 5 then 0x29f1 else 0x29de) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29dc h.wide) h (if cond s 5 then 0x29f1 else 0x29de)
    (op29dc h.wide).step (op29dc h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x29f1 else pcAt 0x29de) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29de [DataModel σ] (h : PrivateCursor code origin s 0x29de)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, PrivateCursor code origin t 0x29e1 ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((memLoad s.external (gpr s 7 + 0) 8).toNat ≤ 0x8f) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29de h.wide) h 0x29e1
    (op29de h.wide).step (op29de h.wide).writes
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 8) 0x8f := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rfl

theorem step29e1 [DataModel σ] (h : PrivateCursor code origin s 0x29e1) :
    ∃ t, PrivateCursor code origin t (if cond s 6 then 0x29f1 else 0x29e3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29e1 h.wide) h (if cond s 6 then 0x29f1 else 0x29e3)
    (op29e1 h.wide).step (op29e1 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 6 then pcAt 0x29f1 else pcAt 0x29e3) = _; cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29e3 [DataModel σ] [StackModel σ] (h : PrivateCursor code origin s 0x29e3) :
    ∃ t, PrivateCursor code origin t 0x2a12 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29e3 h.wide) h 0x2a12
    (op29e3 h.wide).step (op29e3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29e5 [DataModel σ] (h : PrivateCursor code origin s 0x29e5)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, PrivateCursor code origin t 0x29e8 ∧
      gpr t = gpr s ∧
      cond t 3 = !decide ((memLoad s.external (gpr s 7 + 0) 8).toNat < 0xa0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29e5 h.wide) h 0x29e8
    (op29e5 h.wide).step (op29e5 h.wide).writes
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 8) 0xa0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
    rfl

theorem step29e8 [DataModel σ] (h : PrivateCursor code origin s 0x29e8) :
    ∃ t, PrivateCursor code origin t (if cond s 3 then 0x29f1 else 0x29ea) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29e8 h.wide) h (if cond s 3 then 0x29f1 else 0x29ea)
    (op29e8 h.wide).step (op29e8 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 3 then pcAt 0x29f1 else pcAt 0x29ea) = _; cases cond s 3 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29ea [DataModel σ] [StackModel σ] (h : PrivateCursor code origin s 0x29ea) :
    ∃ t, PrivateCursor code origin t 0x2a12 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29ea h.wide) h 0x2a12
    (op29ea h.wide).step (op29ea h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29ec [DataModel σ] (h : PrivateCursor code origin s 0x29ec)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, PrivateCursor code origin t 0x29ef ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((memLoad s.external (gpr s 7 + 0) 8).toNat < 0x90) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29ec h.wide) h 0x29ef
    (op29ec h.wide).step (op29ec h.wide).writes
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 0) 8) 0x90 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]
    rfl

theorem step29ef [DataModel σ] (h : PrivateCursor code origin s 0x29ef) :
    ∃ t, PrivateCursor code origin t (if cond s 2 then 0x2a12 else 0x29f1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29ef h.wide) h (if cond s 2 then 0x2a12 else 0x29f1)
    (op29ef h.wide).step (op29ef h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x2a12 else pcAt 0x29f1) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29f1 [DataModel σ] (h : PrivateCursor code origin s 0x29f1)
    (read : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, PrivateCursor code origin t 0x29f4 ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (memLoad s.external (gpr s 7 + 0) 8) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29f1 h.wide) h 0x29f4
    (op29f1 h.wide).step (op29f1 h.wide).writes
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

theorem step29f4 (h : PrivateCursor code origin s 0x29f4) :
    ∃ t, PrivateCursor code origin t 0x29f8 ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (octet s 8 &&& 0xc0) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29f4 h.wide) h 0x29f8
    (op29f4 h.wide).step (op29f4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

theorem step29f8 (h : PrivateCursor code origin s 0x29f8) :
    ∃ t, PrivateCursor code origin t 0x29fc ∧
      gpr t = gpr s ∧
      cond t 5 = !((octet s 8) == 0x80) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29f8 h.wide) h 0x29fc
    (op29f8 h.wide).step (op29f8 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 8) 0x80 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem step29fc [DataModel σ] (h : PrivateCursor code origin s 0x29fc) :
    ∃ t, PrivateCursor code origin t (if cond s 5 then 0x2a12 else 0x29fe) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29fc h.wide) h (if cond s 5 then 0x2a12 else 0x29fe)
    (op29fc h.wide).step (op29fc h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x2a12 else pcAt 0x29fe) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step29fe (h : PrivateCursor code origin s 0x29fe) :
    ∃ t, PrivateCursor code origin t 0x2a01 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned29fe h.wide) h 0x2a01
    (op29fe h.wide).step (op29fe h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem step2a01 (h : PrivateCursor code origin s 0x2a01) :
    ∃ t, PrivateCursor code origin t 0x2a03 ∧
      gpr t = setReg (gpr s) 2 ((dword s 2 - 1).setWidth 64) ∧
      cond t 5 = !((dword s 2 - 1) == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a01 h.wide) h 0x2a03
    (op2a01 h.wide).step (op2a01 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 2) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = (decSpec (CoreTransfer.status s) (dword s 2)).2 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f]
    rfl

theorem step2a03 [DataModel σ] (h : PrivateCursor code origin s 0x2a03) :
    ∃ t, PrivateCursor code origin t (if cond s 5 then 0x29f1 else 0x2a05) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a03 h.wide) h (if cond s 5 then 0x29f1 else 0x2a05)
    (op2a03 h.wide).step (op2a03 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x29f1 else pcAt 0x2a05) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step2a05 (h : PrivateCursor code origin s 0x2a05) :
    ∃ t, PrivateCursor code origin t 0x2a07 ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 6 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a05 h.wide) h 0x2a07
    (op2a05 h.wide).step (op2a05 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 6 &&& dword s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem step2a07 [DataModel σ] (h : PrivateCursor code origin s 0x2a07) :
    ∃ t, PrivateCursor code origin t (if cond s 5 then 0x2973 else 0x2a0d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a07 h.wide) h (if cond s 5 then 0x2973 else 0x2a0d)
    (op2a07 h.wide).step (op2a07 h.wide).writes
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x2973 else pcAt 0x2a0d) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem step2a0d (h : PrivateCursor code origin s 0x2a0d) :
    ∃ t, PrivateCursor code origin t 0x2a12 ∧
      gpr t = setReg (gpr s) 0 0x1 := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a0d h.wide) h 0x2a12
    (op2a0d h.wide).step (op2a0d h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem step2a14 (h : PrivateCursor code origin s 0x2a14) :
    ∃ t, PrivateCursor code origin t 0x2a19 ∧
      gpr t = setReg (gpr s) 0 0x1 := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a14 h.wide) h 0x2a19
    (op2a14 h.wide).step (op2a14 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Text.Checked
