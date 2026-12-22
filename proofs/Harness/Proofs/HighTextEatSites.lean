import Harness.Proofs.HighTextProtectedFrame
import Harness.Proofs.HighTextSpec
import Harness.Proofs.ProcessHighDeliverOps

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Eat.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Transport (CertWalk ProtectedWalk SafeReturn)

open Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

omit [DataModel σ] in
theorem step2a1b (h : PrivateCursor code a s 0x2a1b) :
    ∃ t, PrivateCursor code a t 0x2a1e ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a1b h.wide) h 0x2a1e (op2a1b h.wide).step (op2a1b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 5) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem saveFrame [StackModel σ] [Separate σ] (h : Binary.Site code s 0x2a1a) (st : Start s) :
    ∃ t, ProtectedSaving code s t 0x2a25 false 5 ∧ gpr t 5 = slotSP s 1 := by
  have p0 := protectedBeginSave (full := false) h st
  obtain ⟨t1,p1,_⟩ := p0.push (rawPin := pinned2a1a h.wide) found (by decide) rfl 0x2a1b 1
    (op2a1a h.wide).step (op2a1a h.wide).writes rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := step2a1b (PrivateCursor.start p1.toSite)
  have top := p1.sp
  have p1 := p1.bp pb gb
  obtain ⟨t2,p2,bp2⟩ := p1.push (rawPin := pinned2a1e h.wide) found (by decide) (p1.keep _ (by decide) (by decide)) 0x2a20 2
    (op2a1e h.wide).step (op2a1e h.wide).writes rfl rfl rfl
  obtain ⟨t3,p3,bp3⟩ := p2.push (rawPin := pinned2a20 h.wide) found (by decide) (p2.keep _ (by decide) (by decide)) 0x2a22 2
    (op2a20 h.wide).step (op2a20 h.wide).writes rfl rfl rfl
  obtain ⟨t4,p4,bp4⟩ := p3.push (rawPin := pinned2a22 h.wide) found (by decide) (p3.keep _ (by decide) (by decide)) 0x2a24 2
    (op2a22 h.wide).step (op2a22 h.wide).writes rfl rfl rfl
  obtain ⟨t5,p5,bp5⟩ := p4.push (rawPin := pinned2a24 h.wide) found (by decide) (p4.keep _ (by decide) (by decide)) 0x2a25 1
    (op2a24 h.wide).step (op2a24 h.wide).writes rfl rfl rfl
  refine ⟨t5,p5,?_⟩
  rw [bp5,bp4,bp3,bp2,gb]; exact top

theorem restoreFrame [StackModel σ] {rax rdx : Word}
    (p5 : ProtectedExit code s t 0x2a52 false 5 m rax rdx) :
    ∃ u, Back s u rax rdx ∧ u.external = m ∧ CertWalk s u ∧
      (PrivatePC (stackTop s) → ProtectedWalk s u) := by
  obtain ⟨t4,p4⟩ := p5.pop (rawPin := pinned2a52 p5.wide) (by decide) 0x2a53 1
    (op2a52 p5.wide).step (op2a52 p5.wide).writes rfl rfl rfl
  obtain ⟨t3,p3⟩ := p4.pop (rawPin := pinned2a53 p4.wide) (by decide) 0x2a55 2
    (op2a53 p4.wide).step (op2a53 p4.wide).writes rfl rfl rfl
  obtain ⟨t2,p2⟩ := p3.pop (rawPin := pinned2a55 p3.wide) (by decide) 0x2a57 2
    (op2a55 p3.wide).step (op2a55 p3.wide).writes rfl rfl rfl
  obtain ⟨t1,p1⟩ := p2.pop (rawPin := pinned2a57 p2.wide) (by decide) 0x2a59 2
    (op2a57 p2.wide).step (op2a57 p2.wide).writes rfl rfl rfl
  obtain ⟨t0,p0⟩ := p1.pop (rawPin := pinned2a59 p1.wide) (by decide) 0x2a5a 1
    (op2a59 p1.wide).step (op2a59 p1.wide).writes rfl rfl rfl
  exact p0.leaveBoth rfl rfl

omit [DataModel σ] in
theorem step2a25 (h : PrivateCursor code a s 0x2a25) :
    ∃ t, PrivateCursor code a t 0x2a27 ∧ gpr t = setReg (gpr s) 3 ((dword s 3 ^^^ dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a25 h.wide) h 0x2a27 (op2a25 h.wide).step (op2a25 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

theorem step2a27 (h : PrivateCursor code a s 0x2a27)
    (rd : DataReadable s (gpr s 7 + 8) 4) :
    ∃ t, PrivateCursor code a t 0x2a2a ∧ gpr t = gpr s ∧
      cond t 2 = decide ((memLoad s.external (gpr s 7 + 8) 32).toNat < (dword s 2).toNat) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a27 h.wide) h 0x2a2a (op2a27 h.wide).step (op2a27 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + 8) 32) (dword s 2) :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem step2a2a (h : PrivateCursor code a s 0x2a2a) :
    ∃ t, PrivateCursor code a t (if cond s 2 then 0x2a50 else 0x2a2c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a2a h.wide) h (if cond s 2 then 0x2a50 else 0x2a2c)
    (op2a2a h.wide).step (op2a2a h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 2 then pcAt 0x2a50 else pcAt 0x2a2c) = _; cases cond s 2 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

omit [DataModel σ] in
theorem step2a2c (h : PrivateCursor code a s 0x2a2c) :
    ∃ t, PrivateCursor code a t 0x2a2f ∧ gpr t = setReg (gpr s) 14 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a2c h.wide) h 0x2a2f (op2a2c h.wide).step (op2a2c h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 14) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a2f (h : PrivateCursor code a s 0x2a2f) :
    ∃ t, PrivateCursor code a t 0x2a32 ∧ gpr t = setReg (gpr s) 15 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a2f h.wide) h 0x2a32 (op2a2f h.wide).step (op2a2f h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 15) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem step2a32 (h : PrivateCursor code a s 0x2a32)
    (rd : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, PrivateCursor code a t 0x2a35 ∧ gpr t = setReg (gpr s) 7 (memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a32 h.wide) h 0x2a35 (op2a32 h.wide).step (op2a32 h.wide).writes
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 7) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a35 (h : PrivateCursor code a s 0x2a35) :
    ∃ t, PrivateCursor code a t 0x2a38 ∧ gpr t = setReg (gpr s) 12 ((dword s 2).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a35 h.wide) h 0x2a38 (op2a35 h.wide).step (op2a35 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 12) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a38 (h : PrivateCursor code a s 0x2a38) :
    ∃ t, PrivateCursor code a t 0x2a3b ∧ gpr t = setReg (gpr s) 2 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a38 h.wide) h 0x2a3b (op2a38 h.wide).step (op2a38 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem step2a3b [StackModel σ] (h : Binary.Site code s 0x2a3b)
    (w : DataWritable s (pushAddr s) 8) : ∃ t, CertPush s t 0x9e (pcAt 0x2a40) :=
  certDirect h w 0x9e 0x2a40 0xffffd65e rfl rfl rfl rfl (by decide)

omit [DataModel σ] in
theorem step2a40 (h : PrivateCursor code a s 0x2a40) :
    ∃ t, PrivateCursor code a t 0x2a42 ∧ gpr t = gpr s ∧ cond t 5 = !(dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a40 h.wide) h 0x2a42 (op2a40 h.wide).step (op2a40 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]

theorem step2a42 (h : PrivateCursor code a s 0x2a42) :
    ∃ t, PrivateCursor code a t (if cond s 5 then 0x2a50 else 0x2a44) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a42 h.wide) h (if cond s 5 then 0x2a50 else 0x2a44)
    (op2a42 h.wide).step (op2a42 h.wide).writes h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x2a50 else pcAt 0x2a44) = _; cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2a44 (h : Binary.Site code s 0x2a44) (l : Layout s.external)
    (ok : Writable (gpr s 15 + 0) 8) :
    ∃ t, CertPut s t 0x2a47 (gpr s 15 + 0) (memLoad s.external (gpr s 15 + 0) 64 + gpr s 12) := by
  refine certPutBlock (pin := pinned2a44 h.wide) (n := 64) h 0x2a47 (l.write ok) (memLoad s.external (gpr s 15 + 0) 64 + gpr s 12)
    (op2a44 h.wide).step (op2a44 h.wide).writes ⟨h.rip,l.write ok,l.rmw _ _ ok⟩
    rfl rfl (by simp only [op2a44,ToolsArgs.certifyAt,addMREffect,applyWrites,List.foldl_cons,List.foldl_nil,Write.apply,Operand.write,Operand.read]; rfl) rfl ?_
  intro t e r
  exact e.agrees.agree (.reg r)
    (by simp [op2a44,ToolsArgs.certifyAt]) rfl

theorem step2a47 (h : Binary.Site code s 0x2a47) (l : Layout s.external)
    (ok : Writable (gpr s 15 + 8) 4) :
    ∃ t, CertPut s t 0x2a4b (gpr s 15 + 8) (memLoad s.external (gpr s 15 + 8) 32 - dword s 14) := by
  refine certPutBlock (pin := pinned2a47 h.wide) (n := 32) h 0x2a4b (l.write ok) (memLoad s.external (gpr s 15 + 8) 32 - dword s 14)
    (op2a47 h.wide).step (op2a47 h.wide).writes ⟨h.rip,l.write ok,l.rmw _ _ ok⟩
    rfl rfl (by simp only [op2a47,ToolsArgs.certifyAt,subMREffect,applyWrites,List.foldl_cons,List.foldl_nil,Write.apply,Operand.write,Operand.read]; rfl) rfl ?_
  intro t e r
  exact e.agrees.agree (.reg r)
    (by simp [op2a47,ToolsArgs.certifyAt]) rfl

omit [DataModel σ] in
theorem step2a4b (h : PrivateCursor code a s 0x2a4b) :
    ∃ t, PrivateCursor code a t 0x2a50 ∧ gpr t = setReg (gpr s) 3 (1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a4b h.wide) h 0x2a50 (op2a4b h.wide).step (op2a4b h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 3) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

omit [DataModel σ] in
theorem step2a50 (h : PrivateCursor code a s 0x2a50) :
    ∃ t, PrivateCursor code a t 0x2a52 ∧ gpr t = setReg (gpr s) 0 ((dword s 3).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned2a50 h.wide) h 0x2a52 (op2a50 h.wide).step (op2a50 h.wide).writes
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 0) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Eat.Checked
