import Kernel.Proofs.ProcessRunKillScanLoop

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

def eperm : Addr := 0xffffffffffffffff

structure PidReady (rs : Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x201dad
  pid : z.regs[15] = rs[6]
  sig : z.regs[3] = rs[2]
  proc : z.regs[12] = rs[7]
  sp : z.regs[4] = 0x123fee0
  ram : z.ram = killStack rs m

structure ScanBase (rs : Regs) (base : Regs) : Prop where
  value : base[14] = esrch
  pid : base[15] = rs[6]
  sig : base[3] = rs[2]
  proc : base[12] = rs[7]
  sp : base[4] = 0x123fee0

theorem kill_goodpid {z : View} {rs : Regs} {m : Ram} (h : PidReady rs m z) (good : ¬ BadPid rs[6]) :
    SysTransition.History.Safe.Proof 4 z (fun y =>
      ScanHead y.regs (killStack rs m) 0 y ∧ ScanBase rs y.regs) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201dad rfl sameMx) with [Direct.Form.signed32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201db4 rfl sameMx) with
    [Direct.PrepMap.test32X,h.pid]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessKill.ip201db7 rfl sameMx) 0x201e39 0x201dbd
    (by decide +kernel) rfl (by decide) rfl ?_
  try simp only [StatusFlags.ofRFLAGS_store]
  split
  case isTrue hc =>
    exfalso
    exact good (by simpa [BadPid] using (test_le _ _).symm.trans hc)
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201dbd rfl sameMx) with [Direct.Form.xor32X]
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,KeepsRegs.refl _ _,h.ram⟩,?_,?_,?_,?_,?_⟩
  · unfold scanRow
    simp
  · simp [esrch]
  · simpa using h.pid
  · simpa using h.sig
  · simpa using h.proc
  · simpa using h.sp

theorem kill_start9 {y : View} {rs : Regs} {m : Ram} (pc : y.pc = 0x201d97)
    (h : KillSetup rs m y) (nine : rs[2] = 9) :
    SysTransition.History.Safe.Proof 2 y (PidReady rs m) := by
  have sig : y.regs[2] = rs[2] := h.keep 2 (by decide) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d97 rfl sameMx) with [sig]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201d9b rfl sameMx) 0x201dad 0x201d9d
    (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isFalse hc => exact (cmp_false nine hc).elim
  apply AvoidCert.done
  exact ⟨rfl,by simpa using h.pid,by simpa using h.sig,by simpa using h.proc,
    by simpa using h.sp,h.ram⟩

theorem kill_start0 {y : View} {rs : Regs} {m : Ram} (pc : y.pc = 0x201d97)
    (h : KillSetup rs m y) (zero : rs[2] = 0) :
    SysTransition.History.Safe.Proof 5 y (PidReady rs m) := by
  have sig : y.regs[2] = rs[2] := h.keep 2 (by decide) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d97 rfl sameMx) with [sig]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201d9b rfl sameMx) 0x201dad 0x201d9d
    (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isTrue hc => exact absurd (zero.symm.trans (cmp_true hc)) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d9d rfl sameMx) with [Direct.Form.signed32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201da4 rfl sameMx) with []
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessKill.ip201da7 rfl sameMx)
    0x201e39 0x201dad (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isTrue hc => exact absurd (h.sig.trans zero) (test_ne hc)
  apply AvoidCert.done
  exact ⟨rfl,by simpa using h.pid,by simpa using h.sig,by simpa using h.proc,
    by simpa using h.sp,h.ram⟩

structure ScanDone (base : Regs) (m : Ram) (v : Addr) (z : View) : Prop where
  pc : z.pc = 0x201e39
  value : z.regs[14] = v
  keep : KeepsRegs [0,1,2,13,14] base z.regs
  ram : z.ram = m

theorem ScanDone.failed {base : Regs} {rs : Regs} {m : Ram} {v : Addr} {z : View}
    (h : ScanDone base (killStack rs m) v z) (b : ScanBase rs base) : Failed rs m v z :=
  ⟨h.pc,h.value,(h.keep 4 (by decide) (by decide)).trans b.sp,h.ram⟩

theorem ScanEnded.failed {base : Regs} {rs : Regs} {m : Ram} {z : View}
    (h : ScanEnded base (killStack rs m) z) (b : ScanBase rs base) : Failed rs m esrch z :=
  ⟨h.pc,(h.keep 14 (by decide) (by decide)).trans b.value,
    (h.keep 4 (by decide) (by decide)).trans b.sp,h.ram⟩

variable {base : Regs} {m : Ram} {k : Nat} {y : View} {p : Addr}

theorem hit_parent (hk : k < 16) (h : ScanHit base m k y) (r12 : base[12] = p)
    (caller : Inside Direct.Inputs (p + 0x2b4) 4) :
    SysTransition.History.Safe.Proof 3 y (fun z =>
      z.pc = (if parentAt m k = memLoad m (p + 0x2b4) 32 then 0x201de7 else 0x201e0f) ∧
      KeepsRegs [0] y.regs z.regs ∧ z.ram = m) := by
  have y12 : y.regs[12] = p := (h.keep 12 (by decide) (by decide)).trans r12
  refine (parentTest hk h.pc h.r13 y12 caller).weaken fun z ⟨zpc,zkeep,zram⟩ => ?_
  rw [h.ram] at zpc
  exact ⟨zpc,zkeep,zram.trans h.ram⟩

theorem hitEperm (hk : k < 16) (h : ScanHit base m k y) (r12 : base[12] = p)
    (caller : Inside Direct.Inputs (p + 0x2b4) 4) (other : parentAt m k ≠ memLoad m (p + 0x2b4) 32) :
    SysTransition.History.Safe.Proof 9 y (ScanDone base m eperm) := by
  refine AvoidCert.bind (k := 6) (hit_parent hk h r12 caller) fun z ⟨zpc,zkeep,zram⟩ => ?_
  rw [ite_eq_right other] at zpc
  refine AvoidCert.bind (k := 3) (scanEperm zpc) fun u ⟨upc,u0,u1,ukeep,uram⟩ => ?_
  have cl : u.regs[1].setWidth 8 = 0 := by simp [u1]
  refine (scanAnswer upc cl).weaken fun w ⟨wpc,w14,wkeep,wram⟩ => ⟨wpc,?_,?_,?_⟩
  · rw [w14,u0]
    rfl
  · exact (h.keep.mono (by decide)).trans (((zkeep.mono (by decide)).trans
      (ukeep.mono (by decide))).trans (wkeep.mono (by decide)))
  · exact wram.trans (uram.trans zram)

theorem hit_signal (hk : k < 16) (h : ScanHit base m k y) (r12 : base[12] = p)
    (caller : Inside Direct.Inputs (p + 0x2b4) 4) (own : parentAt m k = memLoad m (p + 0x2b4) 32) :
    SysTransition.History.Safe.Proof 7 y (fun z =>
      z.pc = (if base[3] = 0 then 0x201e20 else 0x201df3) ∧ z.regs[0] = 0 ∧ z.regs[1] = 0 ∧
      z.regs[2] = (stateAt m k).setWidth 64 ∧ KeepsRegs [0,1] y.regs z.regs ∧ z.ram = m) := by
  refine AvoidCert.bind (k := 4) (hit_parent hk h r12 caller) fun z ⟨zpc,zkeep,zram⟩ => ?_
  rw [ite_eq_left own] at zpc
  have z3 : z.regs[3] = base[3] :=
    (zkeep 3 (by decide) (by decide)).trans (h.keep 3 (by decide) (by decide))
  have z2 : z.regs[2] = (stateAt m k).setWidth 64 := (zkeep 2 (by decide) (by decide)).trans h.state
  refine (signalTest zpc).weaken fun u ⟨upc,u0,u1,ukeep,uram⟩ => ?_
  rw [z3] at upc
  exact ⟨upc,u0,u1,(ukeep 2 (by decide) (by decide)).trans z2,
    (zkeep.mono (by decide)).trans ukeep,uram.trans zram⟩

theorem hitZero (hk : k < 16) (h : ScanHit base m k y) (r12 : base[12] = p)
    (caller : Inside Direct.Inputs (p + 0x2b4) 4) (own : parentAt m k = memLoad m (p + 0x2b4) 32)
    (zero : base[3] = 0) :
    SysTransition.History.Safe.Proof 10 y (ScanDone base m 0) := by
  refine AvoidCert.bind (k := 3) (hit_signal hk h r12 caller own) fun z ⟨zpc,z0,z1,_,zkeep,zram⟩ => ?_
  rw [ite_eq_left zero] at zpc
  have cl : z.regs[1].setWidth 8 = 0 := by simp [z1]
  refine (scanAnswer zpc cl).weaken fun w ⟨wpc,w14,wkeep,wram⟩ => ⟨wpc,w14.trans z0,?_,wram.trans zram⟩
  exact (h.keep.mono (by decide)).trans ((zkeep.mono (by decide)).trans (wkeep.mono (by decide)))

theorem hit_zombie (hk : k < 16) (h : ScanHit base m k y) (r12 : base[12] = p)
    (caller : Inside Direct.Inputs (p + 0x2b4) 4) (own : parentAt m k = memLoad m (p + 0x2b4) 32)
    (nine : base[3] ≠ 0) :
    SysTransition.History.Safe.Proof 9 y (fun z =>
      z.pc = (if stateAt m k = 3 then 0x201e20 else 0x201df8) ∧ z.regs[0] = 0 ∧ z.regs[1] = 0 ∧
      KeepsRegs [0,1] y.regs z.regs ∧ z.ram = m) := by
  refine AvoidCert.bind (k := 2) (hit_signal hk h r12 caller own) fun z ⟨zpc,z0,z1,z2,zkeep,zram⟩ => ?_
  rw [ite_eq_right nine] at zpc
  refine (zombieTest zpc).weaken fun u ⟨upc,uregs,uram⟩ => ?_
  rw [z2,FamilyWait4.narrow] at upc
  exact ⟨upc,by rw [uregs]; exact z0,by rw [uregs]; exact z1,by rw [uregs]; exact zkeep,
    uram.trans zram⟩

theorem hitZombie (hk : k < 16) (h : ScanHit base m k y) (r12 : base[12] = p)
    (caller : Inside Direct.Inputs (p + 0x2b4) 4) (own : parentAt m k = memLoad m (p + 0x2b4) 32)
    (nine : base[3] ≠ 0) (z3 : stateAt m k = 3) :
    SysTransition.History.Safe.Proof 12 y (ScanDone base m 0) := by
  refine AvoidCert.bind (k := 3) (hit_zombie hk h r12 caller own nine) fun z ⟨zpc,z0,z1,zkeep,zram⟩ => ?_
  rw [ite_eq_left z3] at zpc
  have cl : z.regs[1].setWidth 8 = 0 := by simp [z1]
  refine (scanAnswer zpc cl).weaken fun w ⟨wpc,w14,wkeep,wram⟩ => ⟨wpc,w14.trans z0,?_,wram.trans zram⟩
  exact (h.keep.mono (by decide)).trans ((zkeep.mono (by decide)).trans (wkeep.mono (by decide)))

structure VictimCall (base : Regs) (m : Ram) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x200f70
  sp : z.regs[4] = 0x123fed8
  arg : z.regs[7] = scanRow k + 0x20d210
  signal : z.regs[6] = 9
  keep : KeepsRegs [0,1,2,4,6,7,13] base z.regs
  ram : z.ram = memStore m 0x123fed8 (0x201e09 : Addr)

theorem hitVictim (hk : k < 16) (h : ScanHit base m k y) (r12 : base[12] = p)
    (caller : Inside Direct.Inputs (p + 0x2b4) 4) (own : parentAt m k = memLoad m (p + 0x2b4) 32)
    (nine : base[3] ≠ 0) (live : stateAt m k ≠ 3) (sp : base[4] = 0x123fee0) :
    SysTransition.History.Safe.Proof 12 y (VictimCall base m k) := by
  refine AvoidCert.bind (k := 3) (hit_zombie hk h r12 caller own nine) fun z ⟨zpc,_,_,zkeep,zram⟩ => ?_
  rw [ite_eq_right live] at zpc
  have z4 : z.regs[4] = 0x123fee0 :=
    (zkeep 4 (by decide) (by decide)).trans ((h.keep 4 (by decide) (by decide)).trans sp)
  have z13 : z.regs[13] = scanRow k := (zkeep 13 (by decide) (by decide)).trans h.r13
  refine (victimCall zpc z4 z13).weaken fun w ⟨wpc,w4,w7,w6,wkeep,wram⟩ => ⟨wpc,w4,w7,w6,?_,?_⟩
  · exact (h.keep.mono (by decide)).trans ((zkeep.mono (by decide)).trans (wkeep.mono (by decide)))
  · rw [wram,zram]

end Kernel.Proofs.Direct.SlotModel.ProcessKill
