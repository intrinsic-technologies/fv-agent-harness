import Harness.Proofs.SwitchToFP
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

def rootWrites (sp : Word) (cur : Option Slot) (nxt : Slot) (y : Nat) :=
  area (down sp 48) 8 y ∨ (cur ≠ some nxt ∧ area 0x20d1f0 4 y)

def switchWrites (sp : Word) (cur old : Option Slot) (nxt : Slot) (y : Nat) :=
  fpWrites sp old nxt y ∨ rootWrites sp cur nxt y

theorem fpRead (room : Room sp 128) (tr : Trail r k l (fpWrites sp old nxt)) (a : Word) (n : Nat)
    (lo : 0x20d000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x210b10)
    (miss : a.toNat + n/8 ≤ 0x20d1f8 ∨ 0x20d1fc ≤ a.toNat)
    (away : ∀ s : Slot, a.toNat + n/8 ≤ (proc s).toNat ∨ (proc s).toNat+416 ≤ a.toNat) :
    D r l a n = D r k a n := by
  apply tr.read _ _ (by omega)
  intro y hit
  unfold area at hit
  rintro (st|⟨_,own|⟨s,_,fx⟩⟩)
  · have := room.lo; unfold area at st; rw [room.downNat 48 (by decide)] at st; omega
  · have : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl
    unfold area at own; omega
  · have := away s; unfold area at fx; omega

theorem noFx (i s : Slot) {off n : Nat} (lo : 512 ≤ off) (hi : off+n/8 ≤ 912) :
    (field i off).toNat + n/8 ≤ (proc s).toNat ∨
    (proc s).toNat+416 ≤ (field i off).toNat := by
  rw [fieldNat _ (by omega),procNat]
  by_cases cmp : i.val < s.val <;> omega

theorem fpField (room : Room sp 128) (tr : Trail r k l (fpWrites sp old nxt))
    (i : Slot) (off n : Nat) (lo : 512 ≤ off) (hi : off+n/8 ≤ 912) :
    D r l (field i off) n = D r k (field i off) n :=
  fpRead room tr _ _ (by rw [fieldNat _ (by omega)]; omega) (fieldBound i hi)
    (by right; rw [fieldNat _ (by omega)]; omega) (fun s => noFx i s lo hi)

theorem switchField (room : Room sp 128) (tr : Trail r k l (switchWrites sp cur old nxt))
    (i : Slot) (off n : Nat) (lo : 512 ≤ off) (hi : off+n/8 ≤ 912) :
    D r l (field i off) n = D r k (field i off) n := by
  apply tr.read _ _ (by rw [fieldNat _ (by omega)]; omega)
  intro y hit bad
  have := room.lo
  have b : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl
  have d : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl
  unfold area at hit
  rw [fieldNat _ (by omega)] at hit
  rcases bad with (st|⟨_,own|⟨s,_,fx⟩⟩)|(st|⟨_,slot⟩)
  · unfold area at st; rw [room.downNat 48 (by decide)] at st; omega
  · unfold area at own; omega
  · have dis := noFx i s lo hi
    rw [fieldNat _ (by omega)] at dis
    unfold area at fx; omega
  · unfold area at st; rw [room.downNat 48 (by decide)] at st; omega
  · unfold area at slot; omega

theorem rootChange (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201fa0)
    (room : Room sp 128) (c : SwitchRegs r k sp tf saved nxt) (ne : cur ≠ some nxt)
    (cr : D r k (field nxt 728) 64 = rootOf (some nxt)) :
    Walk r k (k+22) (rootOf (some nxt)) 0x201fc1 (rootWrites sp cur nxt) ∧
    SwitchRegs r (k+22) sp tf saved nxt ∧ D r (k+22) 0x20d1f0 32 = key (some nxt) ∧
    Installed (stage r (k+22)) (D r k (field nxt 736) 64) := by
  have e0 := op201fa0 o h (a := field nxt 728) (by rw [c.base]; exact offset _ 728)
    (fieldLoc _ (by decide))
  have e1 := callRoot o hw e0.atEnd (e0.val.trans cr) (rootOk (some nxt))
    (sp := down sp 48) (by rw [e0.other 4 (by decide),c.rsp]; exact downSub sp 40 8)
    (room.push e0.atEnd.bank 48 (by decide)) 0x553f bytes201fa8 rfl (by decide)
  have e2 := op201fad o e1.atEnd (a := field nxt 736)
    (by rw [e1.regs 12,e0.other 12 (by decide),c.base]; exact offset _ 736)
    (fieldLoc _ (by decide))
  have pos : R r (k+5) 4 - 8 = down sp 48 := by
    rw [e2.other 4 (by decide),e1.regs 4,e0.other 4 (by decide),c.rsp]; exact downSub sp 40 8
  have s : Push r (k+5) (rootOf (some nxt)) 0x2074fa (down sp 48) 0x201fba :=
    pushed e2.atEnd.bank (call o e2.atEnd.dest pos (room.push e2.atEnd.bank 48 (by decide))
      0x5540 bytes201fb5 (by decide))
  have a := e0.trail.before e1.trail
  have arg : R r (k+6) 7 = D r k (field nxt 736) 64 := by
    rw [s.other 7 (by decide),e2.val,a.read _ _ (by rw [fieldNat _ (by decide)]; omega)
      (by have := room.lo; unfold area; rw [fieldNat _ (by decide),room.downNat 48 (by decide)]; omega)]
  obtain ⟨b,ptr,regs,seg⟩ := arch_set_user_segs o hw s.atEnd s.ptr s.top (by decide)
  have e4 := op201fba o b.atEnd
  have e3 (j : BitVec 5) (x : j ≠ 0) (y : j ≠ 1) (z : j ≠ 2) :
      R r (k+21) j = R r (k+5) j := by
    by_cases eq : j = 4
    · subst j; rw [ptr,←pos,BitVec.sub_add_cancel]
    exact (regs j x y z eq).trans (s.other j eq)
  have path := ((a.after e2.trail).trans s.trail).after b.trail
  refine ⟨⟨e4.atEnd,(path.join e4.trail).widen (fun _ hit => hit.imp_right (fun h => ⟨ne,h⟩))⟩,
    ⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [e4.regs 3,e3 3 (by decide) (by decide) (by decide),e2.other 3 (by decide),e1.regs 3,e0.other 3 (by decide),c.buf]
  · rw [e4.regs 4,e3 4 (by decide) (by decide) (by decide),e2.other 4 (by decide),e1.regs 4,e0.other 4 (by decide),c.rsp]
  · rw [e4.regs 12,e3 12 (by decide) (by decide) (by decide),e2.other 12 (by decide),e1.regs 12,e0.other 12 (by decide),c.base]
  · rw [e4.regs 13,e3 13 (by decide) (by decide) (by decide),e2.other 13 (by decide),e1.regs 13,e0.other 13 (by decide),c.saved]
  · rw [e4.regs 14,e3 14 (by decide) (by decide) (by decide),e2.other 14 (by decide),e1.regs 14,e0.other 14 (by decide),c.index]

  · rw [e4.val,e3 14 (by decide) (by decide) (by decide),e2.other 14 (by decide),e1.regs 14,
      e0.other 14 (by decide),c.index,keyLow]
  · rw [arg] at seg
    exact sameInstalled (congrArg (segs (α := Unit)) e4.fixed) seg

theorem switchRoot (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201f97)
    (room : Room sp 128) (c : SwitchRegs r k sp tf saved nxt)
    (current : D r k 0x20d1f0 32 = key cur) (cr : D r k (field nxt 728) 64 = rootOf (some nxt)) :
    ∃ l, Walk r k l (rootOf (some nxt)) 0x201fc1 (rootWrites sp cur nxt) ∧
      SwitchRegs r l sp tf saved nxt ∧ D r l 0x20d1f0 32 = key (some nxt) ∧
      (cur ≠ some nxt → Installed (stage r l) (D r k (field nxt 736) 64)) := by
  have e0 := op201f97 o h
  have branch (z : Bool) (hz : decide (cur = some nxt) = z) :
      Walk r k (k+2) (rootOf cur) (if z then 0x201fc1 else 0x201fa0) noWrite ∧
      SwitchRegs r (k+2) sp tf saved nxt := by
    have e1 := op201f9e o e0.atEnd z (by rw [e0.zero,current,c.index,keyLow,←hz]; simp only [keyEq])
    refine ⟨⟨e1.atEnd,e0.trail.trans e1.trail⟩,?_,?_,?_,?_,?_⟩
    · rw [e1.regs 3,e0.regs 3,c.buf]
    · rw [e1.regs 4,e0.regs 4,c.rsp]
    · rw [e1.regs 12,e0.regs 12,c.base]
    · rw [e1.regs 13,e0.regs 13,c.saved]
    · rw [e1.regs 14,e0.regs 14,c.index]
  by_cases eq : cur = some nxt
  · subst cur
    obtain ⟨a,d⟩ := branch true (decide_eq_true rfl)
    exact ⟨k+2,⟨a.atEnd,a.trail.widen (fun _ hit => False.elim hit)⟩,d,
      (a.trail.read _ _ (by decide) (fun _ _ => id)).trans current,fun ne => False.elim (ne rfl)⟩
  obtain ⟨a,d⟩ := branch false (decide_eq_false eq)
  obtain ⟨b,e,st,seg⟩ := rootChange o hw a.atEnd room d eq
    ((a.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id)).trans cr)
  refine ⟨k+24,⟨b.atEnd,a.trail.before b.trail⟩,e,st,fun _ => ?_⟩
  rw [a.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id)] at seg
  exact seg

structure Switched (r : KernelRun) (k l : Nat) (sp tf saved : Word) (cur old : Option Slot)
    (nxt : Slot) : Prop extends Walk r k l (rootOf (some nxt)) 0x201fc1 (switchWrites sp cur old nxt),
      SwitchRegs r l sp tf saved nxt where
  current : D r l 0x20d1f0 32 = key (some nxt)
  owner : D r l 0x20d1f8 32 = key (some nxt)
  fp : touchFP r k l (rootOf cur) old nxt
  fs : cur ≠ some nxt → Installed (stage r l) (D r k (field nxt 736) 64)

end Sched
open Sched

theorem switchTo {cur old : Option Sched.Slot} {nxt : Sched.Slot} {tf saved : Word}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201f43)
    (room : Room sp 128) (ax : R r k 0 = idx nxt) (bx : R r k 3 = tf)
    (rsp : R r k 4 = down sp 40) (save : R r k 13 = saved)
    (owner : D r k 0x20d1f8 32 = key old) (current : D r k 0x20d1f0 32 = key cur)
    (cr : D r k (field nxt 728) 64 = rootOf (some nxt)) :
    ∃ l, Switched r k l sp tf saved cur old nxt := by
  obtain ⟨m,a,c,fp,seen⟩ := switchFP o hw h room ax bx rsp save owner
  have curRead := fpRead room a.trail 0x20d1f0 32 (by decide) (by decide) (by decide)
    (by intro s; left; rw [procNat]; have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl; omega)
  obtain ⟨l,b,d,slot,seg⟩ := switchRoot o hw a.atEnd room c (curRead.trans current)
    ((fpField room a.trail nxt 728 64 (by decide) (by decide)).trans cr)
  refine ⟨l,⟨b.atEnd,a.trail.join b.trail⟩,d,slot,?_,?_,?_⟩
  · rw [b.trail.read _ _ (by decide) ?_,fp]
    have := room.lo
    have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl
    have : (0x20d1f8 : Word).toNat = 0x20d1f8 := rfl
    unfold area rootWrites
    unfold area
    rw [room.downNat 48 (by decide)]
    omega
  · intro ne
    have order := b.trail.order
    obtain ⟨before,t,lo,hi,hit,di⟩ := seen ne
    refine ⟨?_,t,lo,by omega,hit,di⟩
    intro i eq
    obtain ⟨u,first,last,pc,arg⟩ := before i eq
    exact ⟨u,first,by omega,pc,arg⟩
  · rw [fpField room a.trail nxt 736 64 (by decide) (by decide)] at seg
    exact seg

end JobChannel.HTTPS.Agent.Low
