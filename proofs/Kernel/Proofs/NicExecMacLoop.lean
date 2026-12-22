import Kernel.Proofs.NicExecMacSites
import Kernel.Proofs.PrepCopyLoop

namespace Kernel.Proofs.Direct.NicExec.MacCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {m : Ram} {i : Nat}

def Equal (m : Ram) :=
  ∀ j < 6, peek m (0x123feb8 + bump j) = peek m (0x62a9c6 + bump j)

def stack (m : Ram) :=
  memStore (memStore m 0x123fe88 0x208ecc#64) 0x123fe80 0x123ffd0#64

theorem stackFrame (m : Ram) : Frame (fun p => ¬ Window 0x123fe80 16 p) m (stack m) := by
  unfold stack
  direct_frame []

theorem Equal.stackLoads (h : Equal m) (hi : i < 6) :
    memLoad (stack m) (0x123feb8 + bump i) 8 =
    memLoad (stack m) (0x62a9c6 + bump i) 8 := by
  have a : Inside (fun p => ¬ Window 0x123fe80 16 p) 0x123feb8 6 := by
    unfold Inside Window
    simp only [BitVec.reduceToNat]
    constructor
    · decide
    constructor
    · decide
    intros
    omega
  have b : Inside (fun p => ¬ Window 0x123fe80 16 p) 0x62a9c6 6 := by
    unfold Inside Window
    simp only [BitVec.reduceToNat]
    constructor
    · decide
    constructor
    · decide
    intros
    omega
  rw [memLoad_8,memLoad_8]
  change ((peek (stack m) (0x123feb8 + bump i)).getD 0).toBitVec =
    ((peek (stack m) (0x62a9c6 + bump i)).getD 0).toBitVec
  exact congrArg (fun v : Option UInt8 => (v.getD 0).toBitVec)
    ((stackFrame m _ (a.byte i hi)).trans ((h i hi).trans (stackFrame m _ (b.byte i hi)).symm))

structure Loop (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = PrepCopy.next 0x206f20 0x206f36 6 i
  idx : y.regs[1] = bump i
  len : y.regs[2] = 6
  sp : y.regs[4] = 0x123fe80
  src : y.regs[7] = 0x123feb8
  mac : y.regs[6] = 0x62a9c6
  keep : KeepsRegs [0,1,2,4,5,6,7,8] x.regs y.regs
  mem : y.ram = stack x.ram

def loaded (y : View) (v : BitVec 8) : Regs :=
  Vector.set (y.put 0 (v.setWidth 64)) 8 (v.setWidth 64)

theorem Loop.fetch (s : Loop x i y) (hi : i < 6) (eq : Equal x.ram) :
    GuardCert 2 y (fun z => z = ⟨0x206f29,
      loaded y (memLoad y.ram (0x62a9c6 + bump i) 8),y.flags,y.ram⟩) := by
  have ip : y.pc = 0x206f20 := s.pc.trans (by simp [PrepCopy.next,Nat.ne_of_lt hi])
  have a : y.ea (.sib 7 (some 1) 0 .none) 4 = 0x123feb8 + bump i := by
    simp [View.ea,View.reg,Disp.value,s.idx,s.src]
  let v := memLoad y.ram (0x123feb8 + bump i) 8
  let t : View := ⟨0x206f24,y.put 0 (v.setWidth 64),y.flags,y.ram⟩
  have b : t.ea (.sib 6 (some 1) 0 .none) 5 = 0x62a9c6 + bump i := by
    simp [t,View.ea,View.reg,View.put,Disp.value,s.idx,s.mac]
  have left : Inside Inputs 0x123feb8 6 := by direct_bounds
  have right : Inside Inputs 0x62a9c6 6 := by direct_bounds
  refine .issue ip206f20 ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (y.ea (.sib 7 (some 1) 0 .none) 4) 1
    rw [a]
    exact left.sub i 1 hi
  change GuardCert 1 ⟨y.pc+4,y.put 0 ((memLoad y.ram (y.ea (.sib 7 (some 1) 0 .none) 4) 8).setWidth 64),
    y.flags,y.ram⟩ _
  rw [a,ip]
  change GuardCert 1 t _
  refine .issue ip206f24 rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (t.ea (.sib 6 (some 1) 0 .none) 5) 1
    rw [b]
    exact right.sub i 1 hi
  apply GuardCert.done
  change View.mk 0x206f29 (t.put 8 ((memLoad y.ram (t.ea (.sib 6 (some 1) 0 .none) 5) 8).setWidth 64))
      y.flags y.ram = _
  have same : v = memLoad y.ram (0x62a9c6 + bump i) 8 := by
    unfold v
    rw [s.mem]
    exact eq.stackLoads hi
  rw [b,← same]
  rfl

theorem compare (y : View) (v : BitVec 8) :
    GuardCert 2 ⟨0x206f29,loaded y v,y.flags,y.ram⟩
      (fun z => z.pc = 0x206f2e ∧ z.regs = loaded y v ∧ z.ram = y.ram) := by
  refine .issue Form.CheckedGpr.cmpReg8XSite rfl trivial (fun _ => .nil) fun _ => ?_
  change GuardCert 1 ⟨0x206f2c,loaded y v,
    (cmpSpec ((loaded y v)[0].setWidth 8) ((loaded y v)[8].setWidth 8)).store y.flags,y.ram⟩ _
  refine GuardCert.jcc ip206f2c 0x206f3a 0x206f2e (by decide) rfl (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  simp [loaded,View.put]

theorem Loop.advance (s : Loop x i y) (hi : i < 6) (v : BitVec 8)
    (pc : z.pc = 0x206f2e) (regs : z.regs = loaded y v) (ram : z.ram = y.ram) :
    GuardCert 3 z (Loop x (i+1)) := by
  have idx : z.regs[1] = bump i := by simp [regs,loaded,View.put,s.idx]
  have len : z.regs[2] = 6 := by simp [regs,loaded,View.put,s.len]
  apply GuardCert.atPc pc
  guard_step ip206f2e with [idx,bump_next]
  guard_step ip206f31 with [Form.cmp64,len,bump_next]
  refine GuardCert.jcc ip206f34 0x206f20 0x206f36 (by decide +kernel) rfl (by decide) rfl ?_
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,ram.trans s.mem⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact PrepCopy.forward_branch _ _ hi (by decide : 6 < 2^64)
  · simp
  · simp [len]
  · simp [regs,loaded,View.put,s.sp]
  · simp [regs,loaded,View.put,s.src]
  · simp [regs,loaded,View.put,s.mac]
  · intro j hj off
    have na : 0 ≠ j := fun h => off (by simp [h])
    have nc : 1 ≠ j := fun h => off (by simp [h])
    have nr : 8 ≠ j := fun h => off (by simp [h])
    simp [regs,loaded,View.put,na,nc,nr]
    exact s.keep j hj off

theorem Loop.cycle (s : Loop x i y) (hi : i < 6) (eq : Equal x.ram) :
    GuardCert 7 y (Loop x (i+1)) := by
  refine (s.fetch hi eq).bind (m := 5) ?_
  rintro _ rfl
  let v := memLoad y.ram (0x62a9c6 + bump i) 8
  refine (compare y v).bind (m := 3) ?_
  rintro z ⟨pc,regs,ram⟩
  exact s.advance hi v pc regs ram

end Kernel.Proofs.Direct.NicExec.MacCompare
