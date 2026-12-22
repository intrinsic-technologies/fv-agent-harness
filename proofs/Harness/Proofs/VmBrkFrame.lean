import Harness.Proofs.VmBrkOps

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

def oldIndex (r : KernelRun) (k : Nat) (s : Fin 16) := breakIndex (D r k (field s 752) 64)
def newIndex (r : KernelRun) (k : Nat) := breakIndex (R r k 6)

structure HeapBounds (r : KernelRun) (k : Nat) (s : Fin 16) : Prop where
  minimum : 0x100000000 ≤ (D r k (field s 744) 64).toNat
  lo : 0x100000000 ≤ (D r k (field s 752) 64).toNat
  hi : (D r k (field s 752) 64).toNat ≤ 0x102000000

structure BreakFrame (r : KernelRun) (k l : Nat) (s : Fin 16) (sp ret : Word) : Prop where
  stack : Trail r k l (localStack sp)
  ptr : R r l 4 = down sp 56
  bp : R r l 5 = down sp 8
  bx : R r l 3 = proc s
  si : R r l 6 = R r k 6
  words : Words (M r l) (down sp 48) (pickWords r k ret)
  last : R r l 14 = vaAt (newIndex r k)
  first : R r l 15 = vaAt (oldIndex r k s)
  size : R r l 2 = vaAt (oldIndex r k s) - vaAt (newIndex r k)
  oldHi : oldIndex r k s ≤ 8192
  newHi : newIndex r k ≤ 8192

theorem breakFrame (o : Ordinary r) (h : Here r k root 0x201090)
    (room : Room sp 56) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (di : R r k 7 = proc slot) (ok : ¬outsideBreak (M r k) slot (R r k 6))
    (bounds : HeapBounds r k slot) :
    Here r (k+21) root 0x2010e9 ∧ BreakFrame r k (k+21) slot sp ret ∧
    flags (stage r (k+21)) = cmpSpec (vaAt (oldIndex r k slot)) (vaAt (newIndex r k)) := by
  obtain ⟨s,ps,bp,bx,si,ws⟩ := brkInside o h room ptr top di ok
  have a : Put r (k+14) root 0x2010c8 14 (R r (k+14) 6 + 4095) :=
    put s.atEnd.bank (Channel.lea64Step o s.atEnd.dest 0x4c (by decide) 6 (.base 6 (.d32 4095))
      (by decide) rfl rfl bytes2010c1)
  have b := op2010c8 o a.atEnd
  have c := op2010ce o b.atEnd (by rw [b.other 3 (by decide),a.other 3 (by decide),bx])
  have d : Put r (k+17) root 0x2010dc 14 (R r (k+17) 14 &&& 0xfffffffffffff000) :=
    put c.atEnd.bank (Trap.and64Imm32Step o c.atEnd.dest 0x49 0xe6 0xfffff000 (by decide) rfl rfl bytes2010d5)
  have e : Put r (k+18) root 0x2010e3 15 (R r (k+18) 15 &&& 0xfffffffffffff000) :=
    put d.atEnd.bank (Trap.and64Imm32Step o d.atEnd.dest 0x49 0xe7 0xfffff000 (by decide) rfl rfl bytes2010dc)
  have f : Put r (k+19) root 0x2010e6 2 (R r (k+19) 15) :=
    put e.atEnd.bank (Channel.mov64RRStep o e.atEnd.dest 0x4c 0xfa (by decide) rfl bytes2010e3)
  obtain ⟨g,hf⟩ := op2010e6 o f.atEnd
  have pre := a.trail.trans b.trail
  have mid := ((((pre.trans c.trail).trans d.trail).trans e.trail).trans f.trail).trans g.trail
  have eq (j : BitVec 5) (x : j ≠ 14) (y : j ≠ 15) (z : j ≠ 2) : R r (k+21) j = R r (k+14) j := by
    rw [g.other j z,f.other j z,e.other j y,d.other j x,c.other j y,b.other j y,a.other j x]
  have good : (R r k 6).toNat ≤ 0x102000000 ∧ (D r k (field slot 744) 64).toNat ≤ (R r k 6).toNat :=
    ⟨Nat.le_of_not_gt (fun z => ok (.inl z)),Nat.le_of_not_gt (fun z => ok (.inr z))⟩
  obtain ⟨new,hi⟩ := roundBreak _ (Nat.le_trans bounds.minimum good.2) good.1
  obtain ⟨old,lo⟩ := roundBreak _ bounds.lo bounds.hi
  have last : R r (k+20) 14 = vaAt (newIndex r k) := by
    rw [f.other 14 (by decide),e.other 14 (by decide),d.val,c.other 14 (by decide),
      b.other 14 (by decide),a.val,si,new]; rfl
  have first : R r (k+19) 15 = vaAt (oldIndex r k slot) := by
    rw [e.val,d.other 15 (by decide),c.val,b.val,stackField (s.trail.after pre) slot (by decide),
      BitVec.add_comm,old]; rfl
  rw [f.val,first,last] at hf
  refine ⟨g.atEnd,⟨s.trail.after mid,(eq 4 (by decide) (by decide) (by decide)).trans ps,
    (eq 5 (by decide) (by decide) (by decide)).trans bp,(eq 3 (by decide) (by decide) (by decide)).trans bx,
    (eq 6 (by decide) (by decide) (by decide)).trans si,ws.above (Above.plain mid.below),
    (g.other 14 (by decide)).trans last,?_,?_,lo,hi⟩,hf⟩
  · rw [g.other 15 (by decide),f.other 15 (by decide),first]
  · rw [g.val,f.val,first,last]

def breakCell (s : Fin 16) := area (field s 752) 8

theorem breakFinish (o : Ordinary r) (h : Here r l root 0x20116f)
    (room : Room sp 56) (ptr : R r l 4 = down sp 56) (bx : R r l 3 = proc slot)
    (si : R r l 6 = R r k 6) (ws : Words (M r l) (down sp 48) (pickWords r k ret))
    (low : ret.toNat < 2^32) :
    Returned r l (l+10) root ret sp (R r k 6) (breakCell slot) ∧
    D r (l+10) (field slot 752) 64 = R r k 6 := by
  have addr : R r l 3 + 752 = field slot 752 := by
    rw [bx]
    exact (show ∀ s : Fin 16, proc s + 752 = field s 752 from by decide +kernel) slot
  have a := writeBreak o h addr (fieldLoc slot (by decide))
  have b : Put r (l+1) root 0x201179 0 (R r (l+1) 6) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x48 0xf0 (by decide) rfl bytes201176)
  have c : Put r (l+2) root 0x20117d 4 (R r (l+2) 4 + 8) := put b.atEnd.bank
    (Channel.add64Imm8Step o b.atEnd.dest 0x48 0xc4 8 (by decide) rfl rfl bytes201179)
  have ps : R r (l+3) 4 = down sp 48 := by
    rw [c.val,b.other 4 (by decide),a.regs,ptr,←show down sp 48 - 8 = down sp 56 from downSub sp 48 8]
    exact BitVec.sub_add_cancel _ _
  have bc := b.trail.trans c.trail
  have addrNat := fieldNat slot (j := 752) (by decide)
  have stk : Above (M r (l+3)) (M r l) (down sp 48) := by
    intro x lo hi
    apply (a.trail.after bc).byte x (.inl hi)
    have bot := room.lo
    rw [room.downNat 48 (by decide)] at lo
    unfold area
    omega
  obtain ⟨t,endPtr,res,_⟩ := framePop o c.atEnd bytes20117d bytes20117e bytes201180
    bytes201182 bytes201184 bytes201186 bytes201187 ps k (ws.above stk) low
  have post := bc.trans t.trail
  refine ⟨⟨⟨t.atEnd,a.trail.after post⟩,endPtr,?_⟩,?_⟩
  · rw [res,c.other 0 (by decide),b.val,a.regs,si]
  · rw [post.read _ _ (by omega) (fun _ _ z => z),a.val,si]

end VmClock
end JobChannel.HTTPS.Agent.Low
