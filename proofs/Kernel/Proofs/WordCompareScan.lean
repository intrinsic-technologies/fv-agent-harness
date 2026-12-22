import Kernel.Proofs.WordCompareSlot
import Kernel.Proofs.FsRecoveryFlags
import Kernel.Proofs.KernelTables.RuntimeFdTables

namespace Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem ip202149 : Site 0x202149 (Form.jcc 4 0xa) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20214b : Site 0x20214b (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20214e : Site 0x20214e (Form.cmp32 0xf9 0x20) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip202151 : Site 0x202151 (Form.jcc 5 0xed) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202155 : Site 0x202155 (Form.move 0x48 0xc8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

def cell (p : Fin 16) (i : Nat) := slotAddr (procAddr p) (bump i)

def cost (m : Ram) (p : Fin 16) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if memLoad m (cell p i) 16 = 0 then 3 else 5 + cost m p (i+1) k

def head (i : Nat) : Addr := if i = 32 then 0x202153 else 0x202140

structure Found (x : View) (val : Addr) (y : View) : Prop where
  pc : y.pc = 0x202158 ∨ y.pc = 0x202153
  ax : y.regs[0] = val
  regs : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

variable {x : View} {p : Fin 16} {i : Nat}

theorem cell_nat (p : Fin 16) (hi : i < 32) :
    (cell p i).toNat = 0x20d210 + 912*p.val + 776 + 4*i := by
  have a : cell p i = Transport.fdAddr KernelLinkMap.pinned p ⟨i,hi⟩ :=
    (FsRecovery.descriptor_addr p ⟨i,hi⟩).symm
  rw [a,FsRecovery.descriptor_nat]

theorem check (hi : i < 32) (ip : x.pc = 0x202140) (arg : x.regs[7] = procAddr p)
    (idx : x.regs[1] = bump i) :
    Cert 2 x (fun y => y.pc = (if memLoad x.ram (cell p i) 16 = 0 then 0x202155 else 0x20214b)
      ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc ip
  refine .issue ip202140 rfl ?_ fun _ => ?_
  · change Inside Inputs (slotAddr x.regs[7] x.regs[1]) 2
    rw [arg,idx]
    have bound := cell_nat p hi
    change Inside Inputs (cell p i) 2
    exact ⟨by omega,by omega,fun _ _ _ => .inl (.inl ⟨by omega,by omega⟩)⟩
  · change Cert 1 ⟨0x202149,x.regs,(cmpSpec (memLoad x.ram (slotAddr x.regs[7] x.regs[1]) 16)
      0).store x.flags,x.ram⟩ _
    rw [arg,idx]
    refine Cert.jcc ip202149 0x202155 0x20214b (by decide) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,condHolds_4,cmpSpec_ZF,beq_iff_eq,cell]
    rfl

theorem advance (hi : i < 32) (ip : x.pc = 0x20214b) (idx : x.regs[1] = bump i) :
    Cert 3 x (fun y => y.pc = head (i+1) ∧ y.regs = Vector.set x.regs 1 (bump (i+1)) ∧
      y.ram = x.ram) := by
  apply Cert.atPc ip
  refine .issue ip20214b rfl trivial fun _ => ?_
  refine .issue ip20214e rfl trivial fun _ => ?_
  let v := Vector.set x.regs 1 (x.regs[1]+1)
  change Cert 1 ⟨0x202151,v,(cmpSpec (v[1].setWidth 32) 32).store
    ((incSpec (StatusFlags.ofRFLAGS x.flags) x.regs[1]).2.store x.flags),x.ram⟩ _
  unfold v
  have up : bump i + 1 = bump (i+1) := bump_next i
  rw [Vector.getElem_set_self,idx,up]
  refine Cert.jcc ip202151 0x202140 0x202153 (by decide +kernel) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  have eq : (bump (i+1)).setWidth 32 = 32 ↔ i+1 = 32 := by
    constructor
    · intro h
      have t := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth,bump,addr_nat (by omega),Nat.mod_eq_of_lt (by omega)] at t
      exact t
    · intro h
      rw [h]; rfl
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  by_cases last : i+1 = 32
  · rw [eq.mpr last,head,ite_eq_left last]
    decide
  · rw [beq_eq_false_iff_ne.mpr (mt eq.mp last),head,ite_eq_right last]
    decide

theorem scan (k : Nat) (count : i+k = 32) (ip : x.pc = head i) (arg : x.regs[7] = procAddr p)
    (idx : x.regs[1] = bump i) (ax : x.regs[0] = -24) :
    Cert (cost x.ram p i k) x (Found x (firstFree x.ram (procAddr p) i k)) := by
  induction k generalizing i x with
  | zero =>
    have last : i = 32 := count
    exact .done ⟨.inr (ip.trans (ite_eq_left last)),ax,.refl _ _,rfl⟩
  | succ k ih =>
    have hi : i < 32 := by omega
    have test := check hi (ip.trans (ite_eq_right (Nat.ne_of_lt hi))) arg idx
    rw [cost,firstFree]
    change Cert (if memLoad x.ram (cell p i) 16 = 0 then 3 else 5 + cost x.ram p (i+1) k)
      x (Found x (if memLoad x.ram (cell p i) 16 = 0 then bump i else
        firstFree x.ram (procAddr p) (i+1) k))
    by_cases hit : memLoad x.ram (cell p i) 16 = 0
    · rw [ite_eq_left hit,ite_eq_left hit]
      refine test.bind (m := 1) ?_
      rintro y ⟨yp,yr,ym⟩
      rw [ite_eq_left hit] at yp
      refine .issue ip202155 yp trivial fun _ => .done ?_
      change Found x (bump i) ⟨y.pc+3,Vector.set y.regs 0 y.regs[1],y.flags,y.ram⟩
      rw [yp,yr,idx]
      refine ⟨.inl rfl,by simp,?_,ym⟩
      intro j hj free
      have ne : 0 ≠ j := fun e => free (by simp [e])
      simp [ne]
    · rw [ite_eq_right hit,ite_eq_right hit]
      refine (test.bind (m := 3) (R := fun z => z.pc = head (i+1) ∧
        z.regs = Vector.set x.regs 1 (bump (i+1)) ∧ z.ram = x.ram) ?_).bind ?_
      · rintro y ⟨yp,yr,ym⟩
        rw [ite_eq_right hit] at yp
        simpa only [yr,ym] using advance hi yp (by rw [yr,idx])
      · rintro z ⟨zp,zr,zm⟩
        have step := ih (x := z) (i := i+1) (by omega) zp
          (by simp [zr,arg]) (by simp [zr]) (by simp [zr,ax])
        rw [zm] at step
        refine step.weaken ?_
        intro u h
        refine ⟨h.pc,h.ax,?_,h.ram.trans zm⟩
        intro j hj free
        have ne : 1 ≠ j := fun e => free (by simp [e])
        simpa [zr,ne] using h.regs j hj free

end Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc
