import Kernel.Proofs.ProcessRunKillSites
import Kernel.Proofs.PrepMsrKillEntry
import Kernel.Proofs.ProcessRunExecReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep OutsideCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {j : Nat} {s : TraceStates} {i : Fin 16} {ip : Addr} {x u z : View}

def einval : Addr := 0xffffffffffffffea
def esrch : Addr := 0xfffffffffffffffd

def BadSignal (sig : Addr) : Prop := sig ≠ 0 ∧ sig ≠ 9

def BadPid (pid : Addr) : Prop := pid.setWidth 32 = 0 ∨ (pid.setWidth 32).msb = true

def killStack (rs : Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff10 rs[5]) 0x123ff08 rs[15]) 0x123ff00 rs[14])
    0x123fef8 rs[13]) 0x123fef0 rs[12]) 0x123fee8 rs[3]) 0x123fee0 rs[0]

omit [Kernel.Proofs.NetworkConfig] in
theorem killStack_frame (rs : Regs) (m : Ram) :
    Frame (fun p => ¬ Window 0x123fee0 56 p) m (killStack rs m) := by
  direct_frame [killStack]

def outsideKill (i : Fin 16) (p : Addr) : Prop := OutsideCall i p ∧ ¬ Window 0x123fee0 56 p

omit [Kernel.Proofs.NetworkConfig] in
theorem guard_outside_kill {p : Addr} (hp : SysTransition.GuardBytes p) (i : Fin 16) :
    outsideKill i p := by
  refine ⟨hp.outside i,?_⟩
  rcases hp with cur | ⟨_,role⟩ <;> unfold Window at * <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem cmp_self (v : Addr) : condHolds 4#4 (cmpSpec v v) = true := by
  change (v - v == 0) = true
  simp

omit [Kernel.Proofs.NetworkConfig] in
theorem test_nz (af : Bool) (v : Addr) : condHolds 5#4 (testSpec af v v) = !(v == 0) := by
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

omit [Kernel.Proofs.NetworkConfig] in
theorem test_le (af : Bool) (v : BitVec 32) :
    condHolds 14#4 (testSpec af v v) = (v == 0 || v.msb) := by
  change ((v &&& v == 0) || ((v &&& v).msb != false)) = _
  rw [BitVec.and_self]
  cases v.msb <;> simp

omit [Kernel.Proofs.NetworkConfig] in
theorem cmp_true {v w : Addr} (hc : condHolds 4#4 (cmpSpec v w) = true) : v = w := by
  change (v - w == 0) = true at hc
  simpa using BitVec.sub_eq_iff_eq_add.mp (beq_iff_eq.mp hc)

omit [Kernel.Proofs.NetworkConfig] in
theorem test_zero {af : Bool} {v : Addr} (hc : ¬ condHolds 5#4 (testSpec af v v) = true) :
    v = 0 := by
  change ¬ (!(v &&& v == 0)) = true at hc
  rw [BitVec.and_self] at hc
  simpa using hc

structure KillRoute (i : Fin 16) (x u : View) : Prop where
  target : u.pc = 0x201d80
  pid : u.regs[6] = x.regs[7]
  sig : u.regs[2] = x.regs[6]
  fresh : ∃ y, Fresh i x y ∧ KeepsRegs [0,1,2,6,8,9] y.regs u.regs ∧
    u.ram = SysTransition.pushed y

theorem kill_route (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26) :
    SysTransition.History.Safe.Proof 185 x (KillRoute i x) := by
  apply AvoidCert.bind (k := 23) (SysTransition.History.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.History.Safe.Route 0x2082af 0x2084f2 (number y) 12 :=
    num.symm ▸ SysTransition.History.Safe.routeKill
  apply AvoidCert.bind (k := 2)
    (SysTransition.History.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (SysTransition.History.Safe.tail2084f2 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  obtain ⟨_,first,second,_,_⟩ := f.arguments
  refine ⟨pc,?_,?_,y,f,regs ▸ h.toArgs.restored,mem.trans h.mem⟩
  · rw [regs]
    exact (popped_keep z 6 (by decide) (by decide)).trans (h.first.trans first)
  · rw [regs]
    exact (popped_keep z 2 (by decide) (by decide)).trans (h.second.trans second)

structure KillSetup (rs : Regs) (m : Ram) (y : View) : Prop where
  sp : y.regs[4] = 0x123fee0
  bp : y.regs[5] = 0x123ff10
  sig : y.regs[3] = rs[2]
  pid : y.regs[15] = rs[6]
  proc : y.regs[12] = rs[7]
  keep : KeepsRegs [3,4,5,12,15] rs y.regs
  ram : y.ram = killStack rs m

omit [Kernel.Proofs.NetworkConfig] in
theorem kill_enter (rs : Regs) (fl : Addr) (m : Ram) (sp : rs[4] = 0x123ff18) :
    SysTransition.History.Safe.Proof 11 ⟨0x201d80,rs,fl,m⟩
      (fun y => y.pc = 0x201d97 ∧ y.flags = fl ∧ KillSetup rs m y) := by
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d80 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d81 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d84 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d86 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d88 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d8a rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d8c rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d8d rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d8e rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d91 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d94 rfl sameMx) with [sp]
  apply AvoidCert.done
  refine ⟨rfl,rfl,by simp,by simp,by simp,by simp,by simp,?_,rfl⟩
  intro t ht keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,
    Ne.symm keep.2.2.2.2]

structure Failed (rs : Regs) (m : Ram) (v : Addr) (z : View) : Prop where
  pc : z.pc = 0x201e39
  value : z.regs[14] = v
  sp : z.regs[4] = 0x123fee0
  ram : z.ram = killStack rs m

omit [Kernel.Proofs.NetworkConfig] in
theorem kill_signal {y : View} {rs : Regs} {m : Ram} (pc : y.pc = 0x201d97)
    (h : KillSetup rs m y) (bad : BadSignal rs[2]) :
    SysTransition.History.Safe.Proof 5 y (Failed rs m einval) := by
  have sig : y.regs[2] = rs[2] := h.keep 2 (by decide) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d97 rfl sameMx) with [sig]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201d9b rfl sameMx) 0x201dad 0x201d9d
    (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  · next hc => exact absurd (cmp_true hc) bad.2
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d9d rfl sameMx) with [Direct.Form.signed32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201da4 rfl sameMx) with []
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessKill.ip201da7 rfl sameMx) 0x201e39 0x201dad
    (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isFalse hc => exact absurd (h.sig.symm.trans (test_zero hc)) bad.1
  apply AvoidCert.done
  exact ⟨rfl,by simp [einval],by simpa using h.sp,h.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem cmp_false {v w : Addr} (eq : v = w) : ¬ condHolds 4#4 (cmpSpec v w) = true → False :=
  fun hc => hc (by rw [eq]; exact cmp_self w)

omit [Kernel.Proofs.NetworkConfig] in
theorem test_ne {af : Bool} {v : Addr} (hc : condHolds 5#4 (testSpec af v v) = true) : v ≠ 0 := by
  change (!(v &&& v == 0)) = true at hc
  rw [BitVec.and_self] at hc
  simpa using hc

omit [Kernel.Proofs.NetworkConfig] in
theorem bad_le {af : Bool} {v : Addr} (bad : BadPid v) :
    condHolds 14#4 (testSpec af (v.setWidth 32) (v.setWidth 32)) = true := by
  change ((v.setWidth 32 &&& v.setWidth 32 == 0) ||
    ((v.setWidth 32 &&& v.setWidth 32).msb != false)) = true
  rw [BitVec.and_self]
  rcases bad with zero | neg
  · simp [zero]
  · simp [neg]

structure AtPid (rs : Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x201dad
  pid : z.regs[15] = rs[6]
  sp : z.regs[4] = 0x123fee0
  ram : z.ram = killStack rs m

omit [Kernel.Proofs.NetworkConfig] in
theorem kill_badpid {z : View} {rs : Regs} {m : Ram} (h : AtPid rs m z) (bad : BadPid rs[6]) :
    SysTransition.History.Safe.Proof 3 z (Failed rs m esrch) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201dad rfl sameMx) with [Direct.Form.signed32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201db4 rfl sameMx) with
    [Direct.PrepMap.test32X,h.pid]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessKill.ip201db7 rfl sameMx) 0x201e39 0x201dbd
    (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isFalse hc => exact absurd (bad_le bad) hc
  apply AvoidCert.done
  exact ⟨rfl,by simp [esrch],by simpa using h.sp,h.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem kill_pid9 {y : View} {rs : Regs} {m : Ram} (pc : y.pc = 0x201d97)
    (h : KillSetup rs m y) (nine : rs[2] = 9) (bad : BadPid rs[6]) :
    SysTransition.History.Safe.Proof 5 y (Failed rs m esrch) := by
  have sig : y.regs[2] = rs[2] := h.keep 2 (by decide) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201d97 rfl sameMx) with [sig]
  refine AvoidCert.bind (k := 3) (AvoidCert.jcc (stamp _ _ SlotModel.ProcessKill.ip201d9b rfl sameMx)
    0x201dad 0x201d9d (by decide +kernel) rfl (by decide) rfl ?_) fun _ hz => kill_badpid hz bad
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isFalse hc => exact (cmp_false nine hc).elim
  apply AvoidCert.done
  exact ⟨rfl,by simpa using h.pid,by simpa using h.sp,h.ram⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem kill_pid0 {y : View} {rs : Regs} {m : Ram} (pc : y.pc = 0x201d97)
    (h : KillSetup rs m y) (zero : rs[2] = 0) (bad : BadPid rs[6]) :
    SysTransition.History.Safe.Proof 8 y (Failed rs m esrch) := by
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
  refine AvoidCert.bind (k := 3) (AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessKill.ip201da7 rfl sameMx)
    0x201e39 0x201dad (by decide +kernel) rfl (by decide) rfl ?_) fun _ hz => kill_badpid hz bad
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isTrue hc => exact absurd (h.sig.trans zero) (test_ne hc)
  apply AvoidCert.done
  exact ⟨rfl,by simpa using h.pid,by simpa using h.sp,h.ram⟩

structure KillRefused (rs : Regs) (m : Ram) (v : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = v
  bx : z.regs[3] = rs[3]
  stride : z.regs[15] = rs[15]
  mem : z.ram = killStack rs m

omit [Kernel.Proofs.NetworkConfig] in
theorem kill_exit {z : View} {rs : Regs} {m : Ram} {v : Addr} (h : Failed rs m v z)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    SysTransition.History.Safe.Proof 9 z (KillRefused rs m v) := by
  have word : memLoad z.ram 0x123ff18 64 = 0x200cae := by
    rw [h.ram]
    direct_readback [killStack]
    exact ret
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e39 rfl sameMx) with [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e3c rfl sameMx) with [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e40 rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e41 rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e43 rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e45 rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e47 rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessKill.ip201e49 rfl sameMx) with [h.sp]
  · slot_guard [h.sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessKill.ip201e4a rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact word
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp [h.value],?_,?_,h.ram⟩
  · direct_readback [h.ram,killStack]
  · direct_readback [h.ram,killStack]

end Kernel.Proofs.Direct.SlotModel.ProcessKill
