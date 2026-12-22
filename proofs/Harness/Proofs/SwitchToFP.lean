import Harness.Proofs.PickNext
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
variable {cur old : Option Slot} {j stop : Nat} {nxt : Slot} {rv : Word}
variable {tf saved : Word}

structure SwitchRegs (r : KernelRun) (k : Nat) (sp tf saved : Word) (s : Slot) : Prop where
  buf : R r k 3 = tf
  rsp : R r k 4 = down sp 40
  base : R r k 12 = disp s
  saved : R r k 13 = saved
  index : R r k 14 = idx s

def fpEdit (old : Option Slot) (nxt : Slot) (y : Nat) :=
  old ≠ some nxt ∧ (area 0x20d1f8 4 y ∨ ∃ s, old = some s ∧ area (proc s) 416 y)

def fpWrites (sp : Word) (old : Option Slot) (nxt : Slot) (y : Nat) :=
  area (down sp 48) 8 y ∨ fpEdit old nxt y

def touchFP (r : KernelRun) (k l : Nat) (root : Word) (old : Option Slot) (nxt : Slot) :=
  old ≠ some nxt →
    (∀ s, old = some s → ∃ t, k ≤ t ∧ t < l ∧ Reached r t root 0x2074b0 ∧ R r t 7 = proc s ∧ ExecutedFX r t false) ∧
    ∃ t, k ≤ t ∧ t < l ∧ Reached r t root 0x2074c0 ∧ R r t 7 = proc nxt ∧ ExecutedFX r t true

theorem truncKey (c : Option Slot) : ((key c).setWidth 64).setWidth 32 = key c := by
  cases c with
  | none => decide +kernel
  | some i => revert i; decide +kernel

theorem toOwner (o : Ordinary r) (h : Here r k root 0x201f43)
    (ax : R r k 0 = idx nxt) (bx : R r k 3 = tf)
    (rsp : R r k 4 = down sp 40) (save : R r k 13 = saved)
    (owner : D r k 0x20d1f8 32 = key old) (z : Bool) (flag : decide (old = some nxt) = z) :
    Walk r k (k+8) root (if z then 0x201f97 else 0x201f68) noWrite ∧
    SwitchRegs r (k+8) sp tf saved nxt ∧ R r (k+8) 0 = (key old).setWidth 64 := by
  have e0 := op201f43 o h
  have e1 := op201f46 o e0.atEnd
  have e2 := op201f49 o e1.atEnd false (by
    rw [e1.zero,e0.other 0 (by decide),ax,keyLow,decide_eq_false (keyNe nxt)])
  have e3 := op201f53 o e2.atEnd
  have e4 := op201f56 o e3.atEnd
  have e5 := op201f5d o e4.atEnd
  have e6 := op201f63 o e5.atEnd
  have a : R r (k+1) 14 = idx nxt := by rw [e0.val,ax,idxExt]
  have b : R r (k+6) 0 = (key old).setWidth 64 := by
    rw [e5.val,((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).read _ _ (by decide) (fun _ _ => id),owner]
  have e7 := op201f66 o e6.atEnd z (by
    rw [e6.zero,b,e5.other 14 (by decide),e4.other 14 (by decide),e3.other 14 (by decide),
      e2.regs 14,e1.regs 14,a,keyLow,←flag]
    rw [truncKey]
    simp only [keyEq])
  refine ⟨⟨e7.atEnd,(((((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail).trans e6.trail).trans e7.trail)⟩,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [e7.regs 3,e6.regs 3,e5.other 3 (by decide),e4.other 3 (by decide),e3.other 3 (by decide),e2.regs 3,e1.regs 3,e0.other 3 (by decide),bx]
  · rw [e7.regs 4,e6.regs 4,e5.other 4 (by decide),e4.other 4 (by decide),e3.other 4 (by decide),e2.regs 4,e1.regs 4,e0.other 4 (by decide),rsp]
  · rw [e7.regs 12,e6.regs 12,e5.other 12 (by decide),e4.val,e3.val,e2.regs 14,e1.regs 14,a,idxExt,dispEq]
  · rw [e7.regs 13,e6.regs 13,e5.other 13 (by decide),e4.other 13 (by decide),e3.other 13 (by decide),e2.regs 13,e1.regs 13,e0.other 13 (by decide),save]
  · rw [e7.regs 14,e6.regs 14,e5.other 14 (by decide),e4.other 14 (by decide),e3.other 14 (by decide),e2.regs 14,e1.regs 14,e0.val,ax,idxExt]
  · rw [e7.regs 0,e6.regs 0,b]

theorem saveOld (o : Ordinary r) (hw : Hardware r) (h : Here r k root 0x201f75)
    (room : Room sp 128) (c : SwitchRegs r k sp tf saved nxt)
    (ax : R r k 0 = idx slot) :
    Walk r k (k+5) root 0x201f88 (fun y => area (down sp 48) 8 y ∨ area (proc slot) 416 y) ∧
    SwitchRegs r (k+5) sp tf saved nxt ∧ R r (k+5) 15 = R r k 15 ∧
    Reached r (k+3) root 0x2074b0 ∧ R r (k+3) 7 = proc slot ∧ ExecutedFX r (k+3) false := by
  have e0 := op201f75 o h
  have e1 := op201f7c o e0.atEnd
  have pos : R r (k+2) 4 - 8 = down sp 48 := by
    rw [e1.other 4 (by decide),e0.other 4 (by decide),c.rsp]; exact downSub sp 40 8
  have s : Push r (k+2) root 0x2074b0 (down sp 48) 0x201f88 :=
    pushed e1.atEnd.bank (call o e1.atEnd.dest pos (room.push e1.atEnd.bank 48 (by decide))
      0x5528 bytes201f83 (by decide))
  have arg : R r (k+3) 7 = proc slot := by rw [s.other 7 (by decide),e1.val,e0.val,ax,dispEq,procEq]
  have end_ := ctx_save_fp o s.atEnd (hw.save s.atEnd arg) arg s.ptr s.top (by decide)
  have e2 := called s pos end_.1
  refine ⟨⟨e2.atEnd,(e0.trail.trans e1.trail).before e2.trail⟩,⟨?_,?_,?_,?_,?_⟩,?_,s.atEnd.dest,arg,end_.2⟩
  · rw [e2.regs 3,e1.other 3 (by decide),e0.other 3 (by decide),c.buf]
  · rw [e2.regs 4,e1.other 4 (by decide),e0.other 4 (by decide),c.rsp]
  · rw [e2.regs 12,e1.other 12 (by decide),e0.other 12 (by decide),c.base]
  · rw [e2.regs 13,e1.other 13 (by decide),e0.other 13 (by decide),c.saved]
  · rw [e2.regs 14,e1.other 14 (by decide),e0.other 14 (by decide),c.index]
  · rw [e2.regs 15,e1.other 15 (by decide),e0.other 15 (by decide)]

theorem needRestore (o : Ordinary r) (hw : Hardware r) (h : Here r k root 0x201f68)
    (room : Room sp 128) (c : SwitchRegs r k sp tf saved nxt)
    (ax : R r k 0 = (key old).setWidth 64) (diff : old ≠ some nxt) :
    ∃ l, Walk r k l root 0x201f88 (fpWrites sp old nxt) ∧ SwitchRegs r l sp tf saved nxt ∧
      R r l 15 = proc nxt ∧
      ∀ s, old = some s → ∃ t, k ≤ t ∧ t < l ∧ Reached r t root 0x2074b0 ∧ R r t 7 = proc s ∧ ExecutedFX r t false := by
  have e0 := op201f68 o h
  have e1 := op201f70 o e0.atEnd
  have branch (z : Bool) (eq : decide (key old = 0xffffffff) = z) :
      Walk r k (k+3) root (if z then 0x201f88 else 0x201f75) noWrite ∧
      SwitchRegs r (k+3) sp tf saved nxt ∧ R r (k+3) 15 = proc nxt ∧
      R r (k+3) 0 = (key old).setWidth 64 := by
    have e2 := op201f73 o e1.atEnd z (by
      rw [e1.zero,e0.other 0 (by decide),ax,←eq]
      rw [truncKey])
    refine ⟨⟨e2.atEnd,(e0.trail.trans e1.trail).trans e2.trail⟩,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · rw [e2.regs 3,e1.regs 3,e0.other 3 (by decide),c.buf]
    · rw [e2.regs 4,e1.regs 4,e0.other 4 (by decide),c.rsp]
    · rw [e2.regs 12,e1.regs 12,e0.other 12 (by decide),c.base]
    · rw [e2.regs 13,e1.regs 13,e0.other 13 (by decide),c.saved]
    · rw [e2.regs 14,e1.regs 14,e0.other 14 (by decide),c.index]
    · rw [e2.regs 15,e1.regs 15,e0.val,c.base,procEq]
    · rw [e2.regs 0,e1.regs 0,e0.other 0 (by decide),ax]
  cases old with
  | none =>
    obtain ⟨w,g,di,_⟩ := branch true rfl
    exact ⟨k+3,⟨w.atEnd,w.trail.widen (fun _ bad => False.elim bad)⟩,g,di,fun _ e => by cases e⟩
  | some i =>
    obtain ⟨w,g,di,src⟩ := branch false (decide_eq_false (keyNe i))
    obtain ⟨b,d,reg,pc,arg⟩ := saveOld o hw w.atEnd room g (src.trans (keyExt i))
    refine ⟨k+8,⟨b.atEnd,(w.trail.before b.trail).widen ?_⟩,d,reg.trans di,?_⟩
    · intro y hit
      exact hit.imp_right (fun v => ⟨diff,.inr ⟨i,rfl,v⟩⟩)
    · intro s eq; cases eq
      exact ⟨k+6,by omega,by omega,pc,arg⟩

theorem restoreNew (o : Ordinary r) (hw : Hardware r) (h : Here r k root 0x201f88)
    (room : Room sp 128) (c : SwitchRegs r k sp tf saved nxt)
    (row : R r k 15 = proc nxt) (diff : old ≠ some nxt) :
    Walk r k (k+5) root 0x201f97 (fpWrites sp old nxt) ∧
    SwitchRegs r (k+5) sp tf saved nxt ∧ D r (k+5) 0x20d1f8 32 = key (some nxt) ∧
    Reached r (k+2) root 0x2074c0 ∧ R r (k+2) 7 = proc nxt ∧ ExecutedFX r (k+2) true := by
  have e0 := op201f88 o h
  have pos : R r (k+1) 4 - 8 = down sp 48 := by
    rw [e0.other 4 (by decide),c.rsp]; exact downSub sp 40 8
  have s : Push r (k+1) root 0x2074c0 (down sp 48) 0x201f90 :=
    pushed e0.atEnd.bank (call o e0.atEnd.dest pos (room.push e0.atEnd.bank 48 (by decide))
      0x5530 bytes201f8b (by decide))
  have arg : R r (k+2) 7 = proc nxt := by rw [s.other 7 (by decide),e0.val,row]
  have end_ := ctx_restore_fp o s.atEnd (hw.restore s.atEnd arg) arg s.ptr s.top (by decide)
  have e1 := called s pos end_.1
  have e2 := op201f90 o e1.atEnd
  refine ⟨⟨e2.atEnd,((e0.trail.before e1.trail).join e2.trail).widen ?_⟩,
    ⟨?_,?_,?_,?_,?_⟩,?_,s.atEnd.dest,arg,end_.2⟩
  · intro y hit
    rcases hit with (st|bad)|out
    · exact .inl st
    · exact False.elim bad
    · exact .inr ⟨diff,.inl out⟩
  · rw [e2.regs 3,e1.regs 3,e0.other 3 (by decide),c.buf]
  · rw [e2.regs 4,e1.regs 4,e0.other 4 (by decide),c.rsp]
  · rw [e2.regs 12,e1.regs 12,e0.other 12 (by decide),c.base]
  · rw [e2.regs 13,e1.regs 13,e0.other 13 (by decide),c.saved]
  · rw [e2.regs 14,e1.regs 14,e0.other 14 (by decide),c.index]
  · rw [e2.val,e1.regs 14,e0.other 14 (by decide),c.index,keyLow]

theorem switchFP (o : Ordinary r) (hw : Hardware r) (h : Here r k root 0x201f43)
    (room : Room sp 128) (ax : R r k 0 = idx nxt) (bx : R r k 3 = tf)
    (rsp : R r k 4 = down sp 40) (save : R r k 13 = saved)
    (owner : D r k 0x20d1f8 32 = key old) :
    ∃ l, Walk r k l root 0x201f97 (fpWrites sp old nxt) ∧
      SwitchRegs r l sp tf saved nxt ∧ D r l 0x20d1f8 32 = key (some nxt) ∧
      touchFP r k l root old nxt := by
  by_cases eq : old = some nxt
  · obtain ⟨a,c,_⟩ := toOwner o h ax bx rsp save owner true (decide_eq_true eq)
    refine ⟨k+8,⟨a.atEnd,a.trail.widen (fun _ hit => False.elim hit)⟩,c,?_,
      fun ne => False.elim (ne eq)⟩
    rw [a.trail.read _ _ (by decide) (fun _ _ => id),owner,eq]
  obtain ⟨a,c,s⟩ := toOwner o h ax bx rsp save owner false (decide_eq_false eq)
  obtain ⟨l,b,d,di,prior⟩ := needRestore o hw a.atEnd room c s eq
  obtain ⟨e,f,store,pc,arg⟩ := restoreNew o hw b.atEnd room d di eq
  have order := b.trail.order
  refine ⟨l+5,⟨e.atEnd,(a.trail.before b.trail).trans e.trail⟩,f,store,fun _ =>
    ⟨?_,l+2,by omega,by omega,pc,arg⟩⟩
  intro i val
  obtain ⟨t,lo,hi,hit,addr⟩ := prior i val
  exact ⟨t,by omega,by omega,hit,addr⟩

end Sched
end JobChannel.HTTPS.Agent.Low
