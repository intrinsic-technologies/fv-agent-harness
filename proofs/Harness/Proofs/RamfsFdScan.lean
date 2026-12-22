import Harness.Proofs.RamfsEnter

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

variable {slot : Fin 16} {m m' : Ram} {fd : Fin 32} {flags : Word}

def emfile : Word := 0xffffffffffffffe8
def FirstFd (m : Ram) (slot : Fin 16) (fd : Fin 32) := fdOfile m slot fd = 0 ∧
  ∀ j : Fin 32, j.val < fd.val → fdOfile m slot j ≠ 0

def fdReply (m : Ram) (slot : Fin 16) (x : Word) :=
  (x = emfile ∧ ∀ j, fdOfile m slot j ≠ 0) ∨ ∃ j, x = num j.val ∧ FirstFd m slot j

theorem fdOffset (slot : Fin 16) (fd : Fin 32) :
    Roles.procAddr slot + (num fd.val <<< 2) + 0x308 = fdAddr slot fd := by
  have := fd.isLt; have := slot.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    num_val _ (by omega),Dispatch.procAddr_val,fdAddr_val]
  change (_ + 0x308) % 2^64 = _
  omega

theorem flagsOffset (slot : Fin 16) (fd : Fin 32) :
    Roles.procAddr slot + (num fd.val <<< 2) + 0x30a = fdFlagsAddr slot fd := by
  rw [fdFlagsAddr_eq,←fdOffset,BitVec.add_assoc _ (0x308 : Word) 2]; rfl

theorem sameArea.readFd {a b : Nat} (h : sameArea m m' a b) (lo : a ≤ 0x20d210)
    (hi : 0x210b10 ≤ b) (max : b ≤ 0x1600000) (slot : Fin 16) (fd : Fin 32) :
    fdOfile m' slot fd = fdOfile m slot fd ∧ fdFlags m' slot fd = fdFlags m slot fd := by
  have := fdAddr_bounds slot fd
  have a : (fdAddr slot fd + 2).toNat = (fdAddr slot fd).toNat+2 :=
    Pipes.small_add (a := fdAddr slot fd) (i := 2) (by omega)
  unfold fdOfile fdFlags
  rw [fdFlagsAddr_eq,h.load _ _ (by omega) (by omega) max,h.load (fdAddr slot fd + 2) 8 (by omega) (by omega) max]
  exact ⟨rfl,rfl⟩

theorem sameArea.ofile {a b : Nat} (h : sameArea m m' a b) (lo : a ≤ 0x211d60)
    (hi : 0x212960 ≤ b) (max : b ≤ 0x1600000) (i : Fin 128) :
    ofileRefs m' i = ofileRefs m i := by
  have := ofileAddr_bounds i
  exact h.load _ _ (by omega) (by omega) max

def LiveEnds (m : Ram) : Prop := ∀ i : Fin 128, i.val < 8 → ofileRefs m i ≠ 0

theorem FirstEmpty.nonBoot {i : Fin 128} (h : FirstEmpty m i) (live : LiveEnds m) :
    8 ≤ i.val := Nat.le_of_not_gt (fun e => live i e h.1)

private theorem fdScan (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (fuel : Nat) (fd : Fin 32) (limit : 32 ≤ fd.val + fuel)
    (s : Path r k l root sp P v) (pc : v.pc = 0x202140)
    (di : v.g 7 = Roles.procAddr slot) (cx : v.g 1 = num fd.val)
    (ax : v.g 0 = emfile)
    (prior : ∀ j : Fin 32, j.val < fd.val → fdOfile v.ram slot j ≠ 0) :
    ∃ u w, Path r k u root sp P w ∧ w.ram = v.ram ∧
      w.g 4 = v.g 4 ∧ w.g 3 = v.g 3 ∧ w.g 14 = v.g 14 ∧ w.g 15 = v.g 15 ∧ w.g 12 = v.g 12 ∧
      ((w.pc = 0x202153 ∧ w.g 0 = emfile ∧ ∀ j, fdOfile v.ram slot j ≠ 0) ∨
       (w.pc = 0x202158 ∧ w.g 0 = num fd.val ∧ FirstFd v.ram slot fd) ∨
       (w.pc = 0x202158 ∧ ∃ j, w.g 0 = num j.val ∧ FirstFd v.ram slot j)) := by
  induction fuel generalizing fd l v with
  | zero => have := fd.isLt; omega
  | succ n ih =>
    have bd := fdAddr_bounds slot fd
    have a := s.next o i202140 pc (by
      change Readable _ (v.g 7 + (v.g 1 <<< 2) + 0x308) 2
      rw [di,cx,fdOffset]
      exact s.readLow room _ _ (by omega) (by omega))
    have b := a.next o i202149 rfl rfl
    have eq : (memLoad v.ram (fdAddr slot fd) 16 = 0#16) ↔ fdOfile v.ram slot fd = 0 :=
      ⟨fun h => congrArg BitVec.toNat h,fun h => BitVec.eq_of_toNat_eq h⟩
    by_cases hit : fdOfile v.ram slot fd = 0
    · have c := b.next o i202155 (by
        change (if condHolds 4 (cmpSpec (memLoad v.ram (v.g 7 + (v.g 1 <<< 2) + 0x308) 16) (0#16))
          then 0x202155 else 0x20214b) = (0x202155 : Word)
        rw [di,cx,fdOffset,condHolds_4,cmpSpec_ZF,eq.mpr hit,beq_self_eq_true]; rfl) trivial
      exact ⟨_,_,c,rfl,rfl,rfl,rfl,rfl,rfl,.inr (.inl ⟨rfl,cx,hit,prior⟩)⟩
    have c := b.next o i20214b (by
      change (if condHolds 4 (cmpSpec (memLoad v.ram (v.g 7 + (v.g 1 <<< 2) + 0x308) 16) (0#16))
        then 0x202155 else 0x20214b) = (0x20214b : Word)
      rw [di,cx,fdOffset,condHolds_4,cmpSpec_ZF,beq_eq_false_iff_ne.mpr (mt eq.mp hit)]; rfl) trivial
    have d := c.next o i20214e rfl trivial
    have z := d.next o i202151 rfl rfl
    have nxt : v.g 1 + 1 = num (fd.val+1) := by rw [cx]; exact (BitVec.ofNat_add _ _).symm
    have := fd.isLt
    have before (j : Fin 32) (lt : j.val < fd.val+1) : fdOfile v.ram slot j ≠ 0 := by
      by_cases e : j.val = fd.val
      · rw [Fin.ext e]; exact hit
      exact prior j (by omega)
    by_cases last : fd.val+1 = 32
    · refine ⟨_,_,z,rfl,rfl,rfl,rfl,rfl,rfl,.inl ⟨?_,ax,fun j => before j (by have := j.isLt; omega)⟩⟩
      change (if !(condHolds 4 (cmpSpec ((v.g 1+1).setWidth 32) (32#32))) then 0x202140 else 0x202153) = (0x202153 : Word)
      rw [nxt,last,condHolds_4,cmpSpec_ZF]; decide
    have ne : (num (fd.val+1)).setWidth 32 ≠ 32#32 := by
      intro e
      have q := congrArg BitVec.toNat e
      rw [BitVec.toNat_setWidth,num_val _ (by omega)] at q
      change (fd.val+1) % 2^32 = 32 at q; omega
    obtain ⟨u,w,t,mem,st,bx,r14,r15,r12,out⟩ := ih ⟨fd.val+1,by omega⟩
      (by change 32 ≤ fd.val+1+n; omega) z (by
        change (if !(condHolds 4 (cmpSpec ((v.g 1+1).setWidth 32) (32#32))) then 0x202140 else 0x202153) = (0x202140 : Word)
        rw [nxt,condHolds_4,cmpSpec_ZF,beq_eq_false_iff_ne.mpr ne]; rfl) di nxt ax before
    refine ⟨u,w,t,mem,st,bx,r14,r15,r12,?_⟩
    rcases out with bad|⟨p,h,b⟩|z
    · exact .inl bad
    · exact .inr (.inr ⟨p,⟨fd.val+1,by omega⟩,h,b⟩)
    · exact .inr (.inr z)

def fdStack (m : Ram) (sp : Word) :=
  memStore (memStore m (down sp 80) (0x203cda#64)) (down sp 88) (down sp 8)

theorem fd_alloc_slot (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (s : Path r k l root sp P v) (pc : v.pc = 0x203cd5)
    (di : v.g 7 = Roles.procAddr slot) (zero : v.g 6 = 0)
    (ptr : v.g 4 = down sp 72) (bp : v.g 5 = down sp 8) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x203cda ∧ w.ram = fdStack v.ram sp ∧
      w.g 4 = down sp 72 ∧ w.g 5 = down sp 8 ∧ w.g 3 = v.g 3 ∧ w.g 14 = v.g 14 ∧
      w.g 15 = v.g 15 ∧ w.g 12 = v.g 12 ∧ fdReply v.ram slot (w.g 0) := by
  have s := s.pushSlot room i203cd5 o pc 0x203cda 0x202120 72 (by decide) ptr id rfl
  have s := s.pushSlot room i202120 o rfl (down sp 8) 0x202121 80 (by decide) rfl id (by
    change _ = View.push _ _ _
    have b : put v.g 4 (down sp (72+8)) 5 = down sp 8 := bp
    exact congrArg (View.push _ 0x202121) b)
  have s := s.next o i202121 rfl trivial
  have s := s.next o i202124 rfl trivial
  have s := s.next o i20212b rfl trivial
  have s := s.next o i20212e rfl rfl
  have s := s.next o i202130 (by
    change (if condHolds 7 (cmpSpec ((v.g 6).setWidth 32) (31#32)) then 0x202153 else 0x202130) = (0x202130 : Word)
    rw [zero,cmpSpec_ja]; decide) trivial
  have s := s.next o i202132 rfl trivial
  obtain ⟨u,w,t,mem,st,bx,r14,r15,r12,out⟩ := fdScan o room 32 0 (by decide) s rfl di
    (by change ((v.g 6).setWidth 32).setWidth 64 = _; rw [zero]; rfl) rfl (fun j h => by exact False.elim (Nat.not_lt_zero _ h))
  change w.ram = fdStack v.ram sp at mem
  have same : sameArea v.ram (fdStack v.ram sp) 0x20d000 0x629980 :=
    (stackSame (b := 0x203cda#64) room 80 (by decide) (by decide)).trans
      (stackSame (b := down sp 8) room 88 (by decide) (by decide))
  have eq (j : Fin 32) : fdOfile (fdStack v.ram sp) slot j = fdOfile v.ram slot j :=
    (same.readFd (by decide) (by decide) (by decide) slot j).1
  have rt : memLoad w.ram (down sp 80) 64 = 0x203cda := by
    rw [mem,fdStack,stackAway room (by decide) (by decide) (by decide) (by decide) (by decide),
      memLoad_memStore _ _ (by decide) (by decide)]; rfl
  have saved : memLoad w.ram (down sp 88) 64 = down sp 8 := by
    rw [mem,fdStack,memLoad_memStore _ _ (by decide) (by decide)]
  have t := t.castReg 4 (down sp 88) st
  have cases' : (w.pc = 0x202153 ∨ w.pc = 0x202158) ∧ fdReply v.ram slot (w.g 0) := by
    change (w.pc = _ ∧ _ ∧ ∀ j, fdOfile (fdStack v.ram sp) slot j ≠ 0) ∨
      (w.pc = _ ∧ _ ∧ FirstFd (fdStack v.ram sp) slot _) ∨
      (w.pc = _ ∧ ∃ j, _ ∧ FirstFd (fdStack v.ram sp) slot j) at out
    simp only [FirstFd,eq] at out
    rcases out with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b⟩
    · exact ⟨.inl a,.inl ⟨b,c⟩⟩
    · exact ⟨.inr a,.inr ⟨0,b,c⟩⟩
    · exact ⟨.inr a,.inr b⟩
  rcases cases' with ⟨p|p,ans⟩
  · have a := t.next o i202153 p ((t.room room).cell 88 (by decide))
    have a := a.castReg 4 (down sp 80) (down_add sp 80 8)
    have b := a.next o i202154 rfl ⟨(a.room room).cell 80 (by decide),
      by change (memLoad w.ram (down sp 80) 64).toNat < _; rw [rt]; decide⟩
    exact ⟨_,_,b,rt,mem,down_add sp 72 8,saved,bx,r14,r15,r12,ans⟩
  · have a := t.next o i202158 p ((t.room room).cell 88 (by decide))
    have a := a.castReg 4 (down sp 80) (down_add sp 80 8)
    have b := a.next o i202159 rfl ⟨(a.room room).cell 80 (by decide),
      by change (memLoad w.ram (down sp 80) 64).toNat < _; rw [rt]; decide⟩
    exact ⟨_,_,b,rt,mem,down_add sp 72 8,saved,bx,r14,r15,r12,ans⟩

end RamfsMut
end JobChannel.HTTPS.Agent.Low
