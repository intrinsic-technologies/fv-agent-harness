import Kernel.Proofs.ProcessRunKillScan

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev killRegs : List Nat := [0,1,2,13]

structure ScanHead (base : Regs) (m : Ram) (k : Nat) (y : View) : Prop where
  pc : y.pc = 0x201dc0
  r13 : y.regs[13] = scanRow k
  keep : KeepsRegs killRegs base y.regs
  ram : y.ram = m

structure ScanNext (base : Regs) (m : Ram) (k : Nat) (y : View) : Prop where
  pc : y.pc = (if k = 15 then 0x201e34 else 0x201dc0)
  r13 : y.regs[13] = scanRow (k+1)
  keep : KeepsRegs killRegs base y.regs
  ram : y.ram = m

structure ScanEnded (base : Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x201e39
  keep : KeepsRegs killRegs base y.regs
  ram : y.ram = m

abbrev Hit (m : Ram) (pid : BitVec 32) (k : Nat) : Prop := stateAt m k ≠ 0 ∧ pidAt m k = pid

structure ScanHit (base : Regs) (m : Ram) (k : Nat) (y : View) : Prop where
  pc : y.pc = 0x201dd6
  r13 : y.regs[13] = scanRow k
  state : y.regs[2] = (stateAt m k).setWidth 64
  keep : KeepsRegs killRegs base y.regs
  ram : y.ram = m

variable {base : Regs} {m : Ram} {pid : BitVec 32} {k : Nat} {y : View}

theorem skipFree (hk : k < 16) (h : ScanHead base m k y) (e : stateAt m k = 0) :
    SysTransition.History.Safe.Proof 9 y (ScanNext base m k) := by
  refine AvoidCert.bind (k := 5) (stateTest hk h.pc h.r13) fun z ⟨zpc,cl,_,zkeep,zram⟩ => ?_
  rw [h.ram,ite_eq_left e] at zpc
  have z13 : z.regs[13] = scanRow k := (zkeep 13 (by decide) (by decide)).trans h.r13
  refine (scanAdvance hk zpc cl z13).weaken fun w ⟨wpc,w13,wkeep,wram⟩ =>
    ⟨wpc,w13,?_,wram.trans (zram.trans h.ram)⟩
  exact h.keep.trans ((zkeep.mono (by decide)).trans (wkeep.mono (by decide)))

theorem skipMiss (hk : k < 16) (h : ScanHead base m k y) (pid15 : base[15].setWidth 32 = pid)
    (e : stateAt m k ≠ 0) (f : pidAt m k ≠ pid) :
    SysTransition.History.Safe.Proof 11 y (ScanNext base m k) := by
  refine AvoidCert.bind (k := 7) (stateTest hk h.pc h.r13) fun z ⟨zpc,cl,_,zkeep,zram⟩ => ?_
  rw [h.ram,ite_eq_right e] at zpc
  have z13 : z.regs[13] = scanRow k := (zkeep 13 (by decide) (by decide)).trans h.r13
  have z15 : z.regs[15] = base[15] :=
    (zkeep 15 (by decide) (by decide)).trans (h.keep 15 (by decide) (by decide))
  refine AvoidCert.bind (k := 5) (pidTest hk zpc z13) fun u ⟨upc,uregs,uram⟩ => ?_
  rw [zram,h.ram,z15,pid15,ite_eq_right f] at upc
  have ucl : u.regs[1].setWidth 8 = 1 := by rw [uregs]; exact cl
  have u13 : u.regs[13] = scanRow k := by rw [uregs]; exact z13
  refine (scanAdvance hk upc ucl u13).weaken fun w ⟨wpc,w13,wkeep,wram⟩ =>
    ⟨wpc,w13,?_,wram.trans (uram.trans (zram.trans h.ram))⟩
  rw [← uregs] at zkeep
  exact h.keep.trans ((zkeep.mono (by decide)).trans (wkeep.mono (by decide)))

theorem hitStep (hk : k < 16) (h : ScanHead base m k y) (pid15 : base[15].setWidth 32 = pid)
    (hit : Hit m pid k) :
    SysTransition.History.Safe.Proof 6 y (ScanHit base m k) := by
  refine AvoidCert.bind (k := 2) (stateTest hk h.pc h.r13) fun z ⟨zpc,_,z2,zkeep,zram⟩ => ?_
  rw [h.ram,ite_eq_right hit.1] at zpc
  have z13 : z.regs[13] = scanRow k := (zkeep 13 (by decide) (by decide)).trans h.r13
  have z15 : z.regs[15] = base[15] :=
    (zkeep 15 (by decide) (by decide)).trans (h.keep 15 (by decide) (by decide))
  refine (pidTest hk zpc z13).weaken fun u ⟨upc,uregs,uram⟩ => ?_
  rw [zram,h.ram,z15,pid15,ite_eq_left hit.2] at upc
  rw [h.ram] at z2
  refine ⟨upc,by rw [uregs]; exact z13,by rw [uregs]; exact z2,?_,uram.trans (zram.trans h.ram)⟩
  rw [uregs]
  exact h.keep.trans (zkeep.mono (by decide))

theorem lastJump (h : ScanNext base m 15 y) :
    SysTransition.History.Safe.Proof 1 y (ScanEnded base m) := by
  have pc : y.pc = 0x201e34 := h.pc.trans (ite_eq_left rfl)
  exact AvoidCert.jump (stamp _ _ SlotModel.ProcessKill.ip201e34 rfl sameMx) 0x201e39
    (by decide) (by decide) pc (.done ⟨rfl,h.keep,h.ram⟩)

theorem ScanNext.head (h : ScanNext base m k y) (last : k ≠ 15) : ScanHead base m (k+1) y :=
  ⟨h.pc.trans (ite_eq_right last),h.r13,h.keep,h.ram⟩

def slotCost (m : Ram) (pid : BitVec 32) (k : Nat) : Nat :=
  if stateAt m k = 0 then 9 else if pidAt m k = pid then 6 else 11

theorem slotStep (hk : k < 16) (h : ScanHead base m k y) (pid15 : base[15].setWidth 32 = pid) :
    SysTransition.History.Safe.Proof (slotCost m pid k) y
      (fun z => if Hit m pid k then ScanHit base m k z else ScanNext base m k z) := by
  by_cases e : stateAt m k = 0
  · have miss : ¬ Hit m pid k := fun hit => hit.1 e
    unfold slotCost
    rw [ite_eq_left e]
    exact (skipFree hk h e).weaken fun z hz => by simp only [ite_eq_right miss]; exact hz
  · unfold slotCost
    rw [ite_eq_right e]
    by_cases f : pidAt m k = pid
    · have hit : Hit m pid k := ⟨e,f⟩
      rw [ite_eq_left f]
      exact (hitStep hk h pid15 hit).weaken fun z hz => by simp only [ite_eq_left hit]; exact hz
    · have miss : ¬ Hit m pid k := fun hit => f hit.2
      rw [ite_eq_right f]
      exact (skipMiss hk h pid15 e f).weaken fun z hz => by simp only [ite_eq_right miss]; exact hz

def loopCost (m : Ram) (pid : BitVec 32) : Nat → Nat → Nat
  | 0, _ => 0
  | 1, k => slotCost m pid k + (if Hit m pid k then 0 else 1)
  | left+2, k => slotCost m pid k +
      (if Hit m pid k then 0 else loopCost m pid (left+1) (k+1))

def Scan (base : Regs) (m : Ram) (pid : BitVec 32) : Nat → Nat → View → Prop
  | 0, _ => ScanEnded base m
  | 1, k => fun w => if Hit m pid k then ScanHit base m k w else ScanEnded base m w
  | left+2, k => fun w => if Hit m pid k then ScanHit base m k w
      else Scan base m pid (left+1) (k+1) w

theorem loop (pid15 : base[15].setWidth 32 = pid) (left : Nat) :
    ∀ k y, left + 1 + k = 16 → ScanHead base m k y →
      SysTransition.History.Safe.Proof (loopCost m pid (left+1) k) y
        (Scan base m pid (left+1) k) := by
  induction left with
  | zero =>
    intro k y hk h
    have k15 : k = 15 := by omega
    subst k15
    have step := slotStep (by omega) h pid15
    change SysTransition.History.Safe.Proof (slotCost m pid 15 + (if Hit m pid 15 then 0 else 1)) y
      (fun w => if Hit m pid 15 then ScanHit base m 15 w else ScanEnded base m w)
    by_cases c : Hit m pid 15
    · rw [ite_eq_left c]
      exact step.weaken fun w hw => by simp only [ite_eq_left c] at hw ⊢; exact hw
    · rw [ite_eq_right c]
      exact AvoidCert.bind step fun z hz => by
        simp only [ite_eq_right c] at hz
        exact (lastJump hz).weaken fun w hw => by simp only [ite_eq_right c]; exact hw
  | succ left ih =>
    intro k y hk h
    have step := slotStep (by omega) h pid15
    have last : k ≠ 15 := by omega
    change SysTransition.History.Safe.Proof (slotCost m pid k + (if Hit m pid k then 0
        else loopCost m pid (left+1) (k+1))) y
      (fun w => if Hit m pid k then ScanHit base m k w else Scan base m pid (left+1) (k+1) w)
    by_cases c : Hit m pid k
    · rw [ite_eq_left c]
      exact step.weaken fun w hw => by simp only [ite_eq_left c] at hw ⊢; exact hw
    · rw [ite_eq_right c]
      exact AvoidCert.bind step fun z hz => by
        simp only [ite_eq_right c] at hz
        exact (ih (k+1) z (by omega) (hz.head last)).weaken fun w hw => by
          simp only [ite_eq_right c]; exact hw

theorem scan (h : ScanHead base m 0 y) (pid15 : base[15].setWidth 32 = pid) :
    SysTransition.History.Safe.Proof (loopCost m pid 16 0) y (Scan base m pid 16 0) :=
  loop pid15 15 0 y rfl h

end Kernel.Proofs.Direct.SlotModel.ProcessKill
