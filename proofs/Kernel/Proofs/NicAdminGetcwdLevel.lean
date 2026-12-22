import Kernel.Proofs.NicAdminGetcwdMemcpy
import Kernel.Proofs.NicAdminStrnlenFull
import Kernel.Proofs.NicAdminGetcwdNoEnt

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

structure LoopHead (c : BitVec 32) (pos : Addr) (k : Nat) (y : View) : Prop where
  pc : y.pc = 0x204f00
  cur : y.regs[1] = c.setWidth 64
  rpos : y.regs[14] = pos
  sp : y.regs[4] = 0x123feb0
  bp : y.regs[5] = 0x123ff10
  depth : y.regs[15] = BitVec.ofNat 64 k
  bl : y.regs[3].setWidth 8 = 0

def nameAddr (c : BitVec 32) : Addr := BitVec.ofNat 64 (8296 * c.toNat) + 0x222b08

structure AtStrnlen (c : BitVec 32) (y z : View) : Prop where
  pc : z.pc = 0x206ff0
  sp : z.regs[4] = 0x123fea8
  bound : z.regs[6] = 60
  name : z.regs[7] = nameAddr c
  saved : z.regs[12] = c.setWidth 64
  nm : z.regs[13] = nameAddr c
  keep : KeepsRegs [0,4,6,7,12,13] y.regs z.regs
  mem : z.ram = memStore (memStore y.ram 0x123feb8 (BitVec.ofNat 64 (8296 * c.toNat)))
    0x123fea8 (0x204f24 : Addr)

theorem zext_32 (c : BitVec 32) : ((c.setWidth 64).setWidth 32).setWidth 64 = c.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := c.isLt
  simp only [BitVec.toNat_setWidth]
  omega

theorem levelStart {c : BitVec 32} {pos : Addr} {k : Nat} {y : View} (h : LoopHead c pos k y) :
    SysTransition.History.Safe.Proof 8 y (AtStrnlen c y) := by
  have sp := h.sp
  have bp := h.bp
  have cur := h.cur
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f00 rfl sameMx) with [cur,zext_32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f02 rfl sameMx) with
    [Direct.Form.mulImm32,Direct.Form.mul_value,cwd_base]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f09 rfl sameMx) with [bp]
  · slot_guard [bp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f0d rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f14 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f19 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f1c rfl sameMx) with [cur]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f1f rfl sameMx) with [sp,SlotModel.Form.call]
  · slot_guard [sp,View.sp,View.reg]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  all_goals try direct_normalize
  all_goals try trivial
  apply AvoidCert.done
  refine ⟨by simp,by simp,by simp,by simp [nameAddr],by simp,by simp [nameAddr],?_,by simp⟩
  intro t ht kt
  simp at kt
  obtain ⟨h0,h4,h6,h7,h12,h13⟩ := kt
  simp [Ne.symm h0,Ne.symm h4,Ne.symm h6,Ne.symm h7,Ne.symm h12,Ne.symm h13]

def NameLen (m : Ram) (p : Addr) (L : Nat) : Prop :=
  L ≤ 60 ∧ (∀ t, t < L → memLoad m (p + bump t) 8 ≠ 0) ∧ (L < 60 → memLoad m (p + bump L) 8 = 0)

theorem notAbove (a b : Addr) (h : a.toNat ≤ b.toNat) : condHolds 7 (cmpSpec a b) = false := by
  by_cases lt : a.toNat < b.toNat
  · have cf : (cmpSpec a b).CF = true := by
      change decide (a.toNat < b.toNat) = true
      exact decide_eq_true lt
    rw [condHolds_7,cf]
    rfl
  · have eq : a = b := BitVec.eq_of_toNat_eq (by omega)
    have zf : (cmpSpec a b).ZF = true := by
      change (a - b == 0) = true
      rw [eq]
      simp
    rw [condHolds_7,zf]
    simp

theorem storeBl {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {Q : View → Prop} {x : View}
    (site : S 0x204f30 (Form.store8 3 (.base 5 (.d8 0xd7))))
    (ip : x.pc = 0x204f30) (bp : x.regs[5] = 0x123ff10)
    (avoid : Direct.LoaderBoundary.Avoids P (Write.store (0x123fee7 : Addr) (x.regs[3].setWidth 8)).journal)
    (cont : AvoidCert P S n ⟨0x204f33,x.regs,x.flags,memStore x.ram 0x123fee7 (x.regs[3].setWidth 8)⟩ Q) :
    AvoidCert P S (n+1) x Q := by
  have ea : x.ea (.base 5 (.d8 0xd7)) (2 + (AddrMode.base 5 (.d8 0xd7)).tail.length) = 0x123fee7 := by
    simp [View.ea,View.reg,Disp.value,bp]
  refine .issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.ea (.base 5 (.d8 0xd7)) (2 + (AddrMode.base 5 (.d8 0xd7)).tail.length)) 1
    rw [ea]
    first
      | slot_guard []
      | exact ⟨by decide,by decide,fun p lo hi => by
          unfold Workspace
          simp only [BitVec.reduceToNat] at lo hi
          omega⟩
  · change Direct.LoaderBoundary.Avoids P (Write.store (x.ea (.base 5 (.d8 0xd7))
      (2 + (AddrMode.base 5 (.d8 0xd7)).tail.length)) ((x.reg (gprNumber 0 0 3)).setWidth 8)).journal
    rw [ea]
    exact avoid
  · change AvoidCert P S n ⟨x.pc+BitVec.ofNat 64 (2 + (AddrMode.base 5 (.d8 0xd7)).tail.length),x.regs,x.flags,
      memStore x.ram (x.ea (.base 5 (.d8 0xd7)) (2 + (AddrMode.base 5 (.d8 0xd7)).tail.length))
        ((x.reg (gprNumber 0 0 3)).setWidth 8)⟩ Q
    rw [ip,ea]
    exact cont

structure AtMemcpy (c : BitVec 32) (pos : Addr) (L : Nat) (w v : View) : Prop where
  pc : v.pc = 0x206e60
  sp : v.regs[4] = 0x123fea8
  dst : v.regs[7] = (pos - bump L) + 0x629300
  src : v.regs[6] = nameAddr c
  len : v.regs[2] = bump L
  cnt : v.regs[1] = c.setWidth 64
  nxt : v.regs[12] = bump L + 1
  base : v.regs[3] = pos - bump L
  keep : KeepsRegs [1,2,3,4,6,7,12] w.regs v.regs
  mem : v.ram = memStore (memStore w.ram 0x123fee7 (w.regs[3].setWidth 8)) 0x123fea8 (0x204f4b : Addr)

theorem levelFit (c : BitVec 32) (pos : Addr) (L : Nat) {w : View}
    (pc : w.pc = 0x204f24) (rax : w.regs[0] = bump L) (sp : w.regs[4] = 0x123feb0)
    (bp : w.regs[5] = 0x123ff10) (r12 : w.regs[12] = c.setWidth 64)
    (r13 : w.regs[13] = nameAddr c) (r14 : w.regs[14] = pos)
    (fit : (bump L + 1).toNat ≤ pos.toNat) :
    SysTransition.History.Safe.Proof 11 w (AtMemcpy c pos L w) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f24 rfl sameMx) with [r12]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f27 rfl sameMx) with [rax]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f2b rfl sameMx) with [rax,r14]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204f2e rfl sameMx)
    0x204f67 0x204f30 (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204f30) ?ip ?go
  case ip =>
    have na : condHolds 7 (cmpSpec (bump L + 1#64) pos) = false := notAbove _ _ fit
    simp only [StatusFlags.ofRFLAGS_store]
    rw [na]
    rfl
  case go =>
  refine storeBl (stamp _ _ SlotModel.ProcessRun.ip204f30 rfl sameMx) rfl (by simp [bp])
    (SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)) ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f33 rfl sameMx) with [r14]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f36 rfl sameMx) with
    [rax,Direct.UserMap.sub64,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f39 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f40 rfl sameMx) with [r13]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f43 rfl sameMx) with [rax]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f46 rfl sameMx) with [sp,SlotModel.Form.call]
  · slot_guard [sp,View.sp,View.reg]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  all_goals try direct_normalize
  all_goals try trivial
  apply AvoidCert.done
  refine ⟨by simp,by simp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro t ht kt
    simp at kt
    obtain ⟨h1,h2,h3,h4,h6,h7,h12⟩ := kt
    simp [Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h6,Ne.symm h7,Ne.symm h12]
  · simp

theorem storeSlash {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {Q : View → Prop} {x : View}
    {b : Addr} (site : S 0x204f4b (Form.legacyStoreImm8 (.base 3 (.d32 0x6292ff)) 0x2f))
    (ip : x.pc = 0x204f4b) (rbx : x.regs[3] = b) (safe : Inside Workspace (b + 0x6292ff) 1)
    (avoid : Direct.LoaderBoundary.Avoids P (Write.store (b + 0x6292ff) (0x2f : BitVec 8)).journal)
    (cont : AvoidCert P S n ⟨0x204f52,x.regs,x.flags,memStore x.ram (b + 0x6292ff) (0x2f : BitVec 8)⟩ Q) :
    AvoidCert P S (n+1) x Q := by
  have ea : x.ea (.base 3 (.d32 0x6292ff)) (3 + (AddrMode.base 3 (.d32 0x6292ff)).tail.length) =
      b + 0x6292ff := by
    simp [View.ea,View.reg,Disp.value,rbx]
  refine .issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.ea (.base 3 (.d32 0x6292ff))
      (3 + (AddrMode.base 3 (.d32 0x6292ff)).tail.length)) 1
    rw [ea]
    exact safe
  · change Direct.LoaderBoundary.Avoids P (Write.store (x.ea (.base 3 (.d32 0x6292ff))
      (3 + (AddrMode.base 3 (.d32 0x6292ff)).tail.length)) ((0x2f : BitVec 8).signExtend 8)).journal
    rw [ea,BitVec.signExtend_eq]
    exact avoid
  · change AvoidCert P S n ⟨x.pc+BitVec.ofNat 64 (3 + (AddrMode.base 3 (.d32 0x6292ff)).tail.length),
      x.regs,x.flags,memStore x.ram (x.ea (.base 3 (.d32 0x6292ff))
        (3 + (AddrMode.base 3 (.d32 0x6292ff)).tail.length)) ((0x2f : BitVec 8).signExtend 8)⟩ Q
    rw [ip,ea,BitVec.signExtend_eq]
    exact cont

structure AfterCopy (c : BitVec 32) (pos : Addr) (L : Nat) (v : View) : Prop where
  pc : v.pc = 0x204f4b
  sp : v.regs[4] = 0x123feb0
  bp : v.regs[5] = 0x123ff10
  base : v.regs[3] = pos - bump L
  nxt : v.regs[12] = bump L + 1
  rpos : v.regs[14] = pos
  idx : memLoad v.ram 0x123feb8 64 = BitVec.ofNat 64 (8296 * c.toNat)
  lsmall : L ≤ 60
  fit : L + 1 ≤ pos.toNat
  lpos : pos.toNat ≤ 0xff
  small : c.toNat < 256

def slashAddr (pos : Addr) (L : Nat) : Addr := (pos - bump L) + 0x6292ff

def parentOf (m : Ram) (c : BitVec 32) : BitVec 32 :=
  memLoad m (BitVec.ofNat 64 (8296 * c.toNat) + 0x222af8) 32

def levelRam (m : Ram) (pos : Addr) (L : Nat) : Ram :=
  memStore (memStore m (slashAddr pos L) (0x2f : BitVec 8)) 0x123fed8 (pos - bump L - 1)

theorem levelBounds {c : BitVec 32} {pos : Addr} {L : Nat} {v : View} (h : AfterCopy c pos L v) :
    (slashAddr pos L).toNat = pos.toNat - L + 0x6292ff ∧ (bump L).toNat = L := by
  have fit := h.fit
  have lpos := h.lpos
  have ls := h.lsmall
  have bl : (bump L).toNat = L := by
    rw [bump,addr_nat (by omega)]
  refine ⟨?_,bl⟩
  unfold slashAddr
  rw [BitVec.toNat_add,BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega),bl]
  simp only [BitVec.reduceToNat]
  omega

theorem levelReads {c : BitVec 32} {pos : Addr} {L : Nat} {v : View} (h : AfterCopy c pos L v) :
    memLoad (levelRam v.ram pos L) 0x123feb8 64 = BitVec.ofNat 64 (8296 * c.toNat) ∧
    memLoad (levelRam v.ram pos L) (BitVec.ofNat 64 (8296 * c.toNat) + 0x222af8) 32 =
      parentOf v.ram c := by
  obtain ⟨sa,_⟩ := levelBounds h
  have small := h.small
  have fit := h.fit
  have lpos := h.lpos
  have ia : (BitVec.ofNat 64 (8296 * c.toNat) + 0x222af8).toNat = 8296 * c.toNat + 0x222af8 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    simp only [BitVec.reduceToNat]
    omega
  constructor
  · unfold levelRam
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),
      read_past _ _ _ _ _ (by unfold Separate; rw [sa]; simp only [BitVec.reduceToNat]; omega)]
    exact h.idx
  · unfold levelRam parentOf
    rw [read_past _ _ _ _ _ (by unfold Separate; rw [ia]; simp only [BitVec.reduceToNat]; omega),
      read_past _ _ _ _ _ (by unfold Separate; rw [sa,ia]; omega)]

theorem parentInputs (c : BitVec 32) (small : c.toNat < 256) :
    Inside Inputs (BitVec.ofNat 64 (8296 * c.toNat) + 0x222af8) 4 := by
  have ia : (BitVec.ofNat 64 (8296 * c.toNat) + 0x222af8).toNat = 8296 * c.toNat + 0x222af8 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    simp only [BitVec.reduceToNat]
    omega
  refine ⟨by rw [ia]; omega,by rw [ia]; omega,fun p lo hi => ?_⟩
  rw [ia] at lo hi
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem testSelf (af : Bool) (a : BitVec 32) : condHolds 4 (testSpec af a a) = (a == 0) := by
  change (a &&& a == 0) = _
  rw [BitVec.and_self]

theorem testSelf' (af : Bool) (a : BitVec 32) : condHolds (4#4) (testSpec af a a) = (a == 0) := by
  change (a &&& a == 0) = _
  rw [BitVec.and_self]

theorem trunc_zext (a : BitVec 32) : (a.setWidth 64).setWidth 32 = a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [BitVec.toNat_setWidth]
  omega

theorem depthSub (k : Nat) (lo : 1 ≤ k) (hk : k < 2^32) :
    BitVec.ofNat 32 k - 1#32 = BitVec.ofNat 32 (k-1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem depthZext (k : Nat) (hk : k < 2^32) : (BitVec.ofNat 32 k).setWidth 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem decNZ (f : StatusFlags) (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 256) :
    condHolds (5#4) (decSpec f (BitVec.ofNat 32 k)).snd = true := by
  rw [show (5#4 : BitVec 4) = 5 from rfl,condHolds_5]
  simp only [decSpec,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
  intro e
  have t := congrArg BitVec.toNat e
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.reduceToNat] at t
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
