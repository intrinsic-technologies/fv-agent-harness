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
theorem at23ab (h : PrivateCursor code a s 0x23ab) :
    ∃ t, PrivateCursor code a t 0x23ae ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23ab h.wide) h 0x23ae (op23ab h.wide).step (op23ab h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 5) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem save [StackModel σ] [Separate σ] (h : Binary.Site code s 0x23aa) (st : Start s) :
    ∃ t, ProtectedSaving code s t 0x23b7 true 6 ∧ gpr t 5 = slotSP s 1 := by
  have p0 := protectedBeginSave (full := true) h st
  obtain ⟨t1,p1,_⟩ := p0.push found (by decide) rfl 0x23ab 1
    (op23aa h.wide).step (op23aa h.wide).writes rfl rfl rfl
    (rawPin := pinned23aa h.wide)
  obtain ⟨b,pb,gb⟩ := at23ab (PrivateCursor.start p1.toSite)
  have top := p1.sp
  have p1 := p1.bp pb gb
  obtain ⟨t2,p2,bp2⟩ := p1.push found (by decide) (p1.keep _ (by decide) (by decide)) 0x23b0 2
    (op23ae h.wide).step (op23ae h.wide).writes rfl rfl rfl
    (rawPin := pinned23ae h.wide)
  obtain ⟨t3,p3,bp3⟩ := p2.push found (by decide) (p2.keep _ (by decide) (by decide)) 0x23b2 2
    (op23b0 h.wide).step (op23b0 h.wide).writes rfl rfl rfl
    (rawPin := pinned23b0 h.wide)
  obtain ⟨t4,p4,bp4⟩ := p3.push found (by decide) (p3.keep _ (by decide) (by decide)) 0x23b4 2
    (op23b2 h.wide).step (op23b2 h.wide).writes rfl rfl rfl
    (rawPin := pinned23b2 h.wide)
  obtain ⟨t5,p5,bp5⟩ := p4.push found (by decide) (p4.keep _ (by decide) (by decide)) 0x23b6 2
    (op23b4 h.wide).step (op23b4 h.wide).writes rfl rfl rfl
    (rawPin := pinned23b4 h.wide)
  obtain ⟨t6,p6,bp6⟩ := p5.push found (by decide) (p5.keep _ (by decide) (by decide)) 0x23b7 1
    (op23b6 h.wide).step (op23b6 h.wide).writes rfl rfl rfl
    (rawPin := pinned23b6 h.wide)
  refine ⟨t6,p6,?_⟩
  rw [bp6,bp5,bp4,bp3,bp2,gb]; exact top

omit [DataModel σ] in
theorem at23b7 (h : PrivateCursor code a s 0x23b7) :
    ∃ t, PrivateCursor code a t 0x23bb ∧ gpr t = setReg (gpr s) 4 (gpr s 4 - 0x48) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23b7 h.wide) h 0x23bb (op23b7 h.wide).step (op23b7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 4) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at23bb (h : PrivateCursor code a s 0x23bb) :
    ∃ t, PrivateCursor code a t 0x23be ∧ gpr t = setReg (gpr s) 14 ((dword s 6).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23bb h.wide) h 0x23be (op23bb h.wide).step (op23bb h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

theorem at23be (h : PrivateCursor code a s 0x23be)
    (rd : DataReadable s 0x100166694 4) :
    ∃ t, PrivateCursor code a t 0x23c4 ∧ gpr t = setReg (gpr s) 3 ((memLoad s.external 0x100166694 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23be h.wide) h 0x23c4 (op23be h.wide).step (op23be h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at23c4 (h : PrivateCursor code a s 0x23c4) :
    ∃ t, PrivateCursor code a t 0x23ca ∧
      gpr t = gpr s ∧ cond t 4 = ((dword s 3 &&& 0xfffffffd) == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23c4 h.wide) h 0x23ca (op23c4 h.wide).step (op23c4 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 3 &&& 0xfffffffd) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f]

omit [DataModel σ] in
theorem at23ca (h : PrivateCursor code a s 0x23ca) :
    ∃ t, PrivateCursor code a t 0x23cd ∧ gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23ca h.wide) h 0x23cd (op23ca h.wide).step (op23ca h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem at23cd (h : Binary.Site code s 0x23cd) (w : DataWritable s 0x100166694 4) :
    ∃ t, CertPut s t 0x23d7 0x100166694 (0x4#32) := by
  refine certPutBlock (pin := pinned23cd h.wide) (n := 32) h 0x23d7 w (0x4#32)
    (op23cd h.wide).step (op23cd h.wide).writes ⟨h.rip,w⟩
    rfl rfl ?_ rfl ?_
  · simp only [op23cd,ToolsArgs.certifyAt,movM32Imm32Effect,storeResult]; rfl
  · intro t e r
    exact e.agrees.agree (.reg r) (by simp [op23cd,ToolsArgs.certifyAt,movM32Imm32Effect]) rfl

omit [DataModel σ] in
theorem at23d7 (h : PrivateCursor code a s 0x23d7) :
    ∃ t, PrivateCursor code a t 0x23db ∧ gpr t = setReg (gpr s) 1 (((gpr s 14 + 0xffffffffffffffff).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23d7 h.wide) h 0x23db (op23d7 h.wide).step (op23d7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 1) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at23db (h : PrivateCursor code a s 0x23db) :
    ∃ t, PrivateCursor code a t 0x23dd ∧ gpr t = setReg (gpr s) 2 ((dword s 2 ^^^ dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23db h.wide) h 0x23dd (op23db h.wide).step (op23db h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at23dd (h : PrivateCursor code a s 0x23dd) :
    ∃ t, PrivateCursor code a t 0x23e3 ∧ gpr t = setReg (gpr s) 13 (0x0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23dd h.wide) h 0x23e3 (op23dd h.wide).step (op23dd h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 13) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at23e3 (h : PrivateCursor code a s 0x23e3) :
    ∃ t, PrivateCursor code a t 0x23e9 ∧
      gpr t = gpr s ∧ cond t 7 = !decide ((dword s 1).toNat ≤ 0x1fffff) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23e3 h.wide) h 0x23e9 (op23e3 h.wide).step (op23e3 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (0x1fffff) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]; rfl

theorem at23e9 (h : PrivateCursor code a s 0x23e9) :
    ∃ t, PrivateCursor code a t (if cond s 7 then 0x287c else 0x23ef) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23e9 h.wide) h (if cond s 7 then 0x287c else 0x23ef)
    (op23e9 h.wide).step (op23e9 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 7 then pcAt 0x287c else pcAt 0x23ef) = _; cases cond s 7 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at23ef (h : PrivateCursor code a s 0x23ef) :
    ∃ t, PrivateCursor code a t 0x23f1 ∧
      gpr t = gpr s ∧ cond t 4 = (octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23ef h.wide) h 0x23f1 (op23ef h.wide).step (op23ef h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

theorem at23f1 (h : PrivateCursor code a s 0x23f1) :
    ∃ t, PrivateCursor code a t (if cond s 4 then 0x287c else 0x23f7) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23f1 h.wide) h (if cond s 4 then 0x287c else 0x23f7)
    (op23f1 h.wide).step (op23f1 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x287c else pcAt 0x23f7) = _; cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem at23f7 (h : PrivateCursor code a s 0x23f7) :
    ∃ t, PrivateCursor code a t 0x23fa ∧ gpr t = setReg (gpr s) 12 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23f7 h.wide) h 0x23fa (op23f7 h.wide).step (op23f7 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem at23fa (h : PrivateCursor code a s 0x23fa) :
    ∃ t, PrivateCursor code a t 0x23fd ∧ gpr t = setReg (gpr s) 6 ((dword s 14).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned23fa h.wide) h 0x23fd (op23fa h.wide).step (op23fa h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at23fd [StackModel σ] (h : Binary.Site code s 0x23fd)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x2960 (pcAt 0x2402) :=
  certDirect (pin := pinned23fd h.wide) h w 0x2960 0x2402 0x55e rfl rfl rfl rfl (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
