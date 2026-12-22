import Kernel.Proofs.SysTransitionTokenCheck

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option pp.structureInstances false

variable {x y : View}

def savedStack (x : View) :=
  memStore (memStore x.ram 0x123ff10 x.regs[5]) 0x123ff08 0x200a9f#64

structure Copy (x y : View) : Prop where
  pc : y.pc = 0x205b90
  sp : y.regs[4] = 0x123ff08
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[7] = 0x20d210
  dst : y.regs[6] = x.regs[6]
  src : y.regs[2] = Direct.FsRun.kva (pool x.ram)
  len : y.regs[1] = size x.ram
  keep : KeepsRegs [0,1,2,4,5,8] x.regs y.regs
  mem : y.ram = savedStack x

theorem Copy.words (h : Copy x y) (entry : Entry x) :
    memLoad y.ram 0x123ff08 64 = 0x200a9f ∧ memLoad y.ram 0x123ff10 64 = x.regs[5] ∧
    memLoad y.ram 0x123ff18 64 = 0x200cae := by
  rw [h.mem,savedStack]
  simp (disch := decide +kernel) [read_back,read_past]
  exact entry.ret

theorem Copy.frame (h : Copy x y) : Frame Outside x.ram y.ram := by
  rw [h.mem,savedStack]
  refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  · apply Frame.afterWrite _ _ _ (.refl _) (by decide)
    intro p hp lo hi
    apply hp
    unfold Window
    simp only [BitVec.reduceToNat] at lo hi
    omega
  · intro p hp lo hi
    apply hp
    unfold Window
    simp only [BitVec.reduceToNat] at lo hi
    omega

theorem Copy.pinned (h : Copy x y) (base : pool x.ram = 0x100000000) :
    y.regs[2] = 0xffff800100000000 := by
  rw [h.src,base]
  decide +kernel

theorem saveWord {a v : Addr} (lo : 0x123ff08 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff18) :
    Avoids Outside (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp miss
    apply miss
    unfold Window at *
    omega

theorem callCopy (entry : Entry x) (s : Stage x 0x200a74 invalid (size x.ram) y) :
    Code 10 y (Copy x) := by
  have sp := (s.keep 4 (by decide) (by decide)).trans entry.sp
  have bp := s.keep 5 (by decide) (by decide)
  have ptr := (s.keep 7 (by decide) (by decide)).trans entry.proc
  have dst := s.keep 6 (by decide) (by decide)
  have test (af : Bool) (v : Addr) : condHolds 4#4 (testSpec af v v) = (v == 0) :=
    Direct.Form.test_equal _ _
  have base : memLoad y.ram 0x20d000#64 64 = pool x.ram := by rw [s.mem]; rfl
  have load : memLoad (memStore y.ram 0x123ff10#64 y.regs[5]) 0x20d000#64 64 = pool x.ram := by
    exact (read_past y.ram 0x123ff10#64 y.regs[5] 0x20d000#64 64 (by decide)).trans base
  apply AvoidCert.atPc s.pc
  slot_avoid_step ip200a74 with [sp]
  · slot_guard []
  · exact saveWord (by decide) (by decide)
  slot_avoid_step ip200a75 with []
  slot_avoid_step ip200a78 with [load,base]
  · slot_guard []
  slot_avoid_step ip200a7f with []
  slot_avoid_step ip200a82 with []
  slot_avoid_step ip200a86 with []
  slot_avoid_step ip200a90 with []
  slot_avoid_step ip200a93 with []
  slot_avoid_step ip200a96 with [test]
  refine AvoidCert.call ip200a9a 0x205b90 0x200a9f (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact saveWord (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp [ptr],by simp [dst],?_,by simp [s.len],?_,?_⟩
  · simp [Direct.FsRun.kva] <;> rfl
  · intro j hj keep
    have old := s.keep j hj (by simp at keep ⊢; omega)
    simp at keep
    simp (disch := omega) [old]
  · simp [savedStack,bp,s.mem]

/-- The kernel reads the inode directly. An invalid entry never reaches copy_to_user. -/
def result (x : View) : View → Prop :=
  if inode x.ram = 3 then
    if size x.ram = 0 then ErrorReturn x missing
    else if 1024 < (size x.ram).toNat then ErrorReturn x invalid
    else if block x.ram = 1 then Copy x else ErrorReturn x invalid
  else ErrorReturn x missing

def cost (m : Ram) : Nat :=
  if inode m = 3 then
    if size m = 0 then 7
    else if 1024 < (size m).toNat then 10
    else if block m = 1 then 21 else 12
  else 4

theorem prepare (entry : Entry x) : Code (cost x.ram) x (result x) := by
  have first := checkId entry
  unfold cost result
  by_cases id : inode x.ram = 3
  case neg =>
    simp only [ite_eq_right id] at first ⊢
    exact first.bind (k := 1) fun _ h => reject entry h
  simp only [ite_eq_left id] at first ⊢
  have second := first.bind (k := 3) fun _ h => checkEmpty h
  by_cases empty : size x.ram = 0
  · simp only [ite_eq_left empty] at second ⊢
    exact second.bind (k := 1) fun _ h => reject entry h
  simp only [ite_eq_right empty] at second ⊢
  have third := second.bind (k := 3) fun _ h => checkLimit h
  by_cases large : 1024 < (size x.ram).toNat
  · simp only [ite_eq_left large] at third ⊢
    exact third.bind (k := 1) fun _ h => reject entry h
  simp only [ite_eq_right large] at third ⊢
  have fourth := third.bind (k := 2) fun _ h => checkBlock h
  by_cases mapped : block x.ram = 1
  · simp only [ite_eq_left mapped] at fourth ⊢
    exact fourth.bind (k := 10) fun _ h => callCopy entry h
  · simp only [ite_eq_right mapped] at fourth ⊢
    exact fourth.bind (k := 1) fun _ h => reject entry h

theorem ready (entry : Entry x) (id : inode x.ram = 3) (present : size x.ram ≠ 0)
    (fits : (size x.ram).toNat ≤ 1024) (mapped : block x.ram = 1) : Code 21 x (Copy x) := by
  simpa only [cost,result,ite_eq_left id,ite_eq_right present,ite_eq_right (Nat.not_lt.mpr fits),
    ite_eq_left mapped] using prepare entry

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
