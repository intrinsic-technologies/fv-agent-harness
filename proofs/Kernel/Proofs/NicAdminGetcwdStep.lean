import Kernel.Proofs.NicAdminGetcwdSetup
import Kernel.Proofs.NicAdminGetcwdLevelExit

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

theorem nameNat (c : BitVec 32) (small : c.toNat < 256) :
    (nameAddr c).toNat = 8296 * c.toNat + 0x222b08 := by
  unfold nameAddr
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  simp only [BitVec.reduceToNat]
  omega

theorem nameInputs (c : BitVec 32) (small : c.toNat < 256) : Inside Inputs (nameAddr c) 60 := by
  have nn := nameNat c small
  refine ⟨by rw [nn]; omega,by rw [nn]; omega,fun p lo hi => ?_⟩
  rw [nn] at lo hi
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem nameByte (c : BitVec 32) (small : c.toNat < 256) (t : Nat) (ht : t < 60) :
    (nameAddr c + bump t).toNat = 8296 * c.toNat + 0x222b08 + t := by
  rw [show bump t = BitVec.ofNat 64 t from rfl,addr_sum _ _ (by rw [nameNat c small]; omega),
    nameNat c small]

def strnlenCost (L : Nat) : Nat := if L < 60 then 6 + (5*L + 4) else 6 + (5*59 + 8)

theorem strnlen_cost (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (sp : rs[4] = 0x123fea8) (bound : rs[6] = 60)
    (name : Inside Inputs rs[7] 60) (low : rs[7].toNat + 60 ≤ 0x1220000)
    (ret : memLoad m 0x123fea8 64 = 0x204f24) {L : Nat} (len : NameLen m rs[7] L) :
    SysTransition.History.Safe.Proof (strnlenCost L) ⟨0x206ff0,rs,fl,m⟩
      (NicAdmin.Strnlen.Done rs m L) := by
  obtain ⟨le,nz,zero⟩ := len
  unfold strnlenCost
  by_cases short : L < 60
  · rw [ite_eq_left short]
    exact NicAdmin.Strnlen.strnlen_short rs fl m sp bound name low ret L short nz (zero short)
  · rw [ite_eq_right short]
    have eq : L = 60 := by omega
    subst eq
    exact NicAdmin.Strnlen.strnlen_full rs fl m sp bound name low ret nz

structure KDone (c : BitVec 32) (pos : Addr) (k L : Nat) (y w : View) : Prop where
  pc : w.pc = 0x204f24
  rax : w.regs[0] = bump L
  sp : w.regs[4] = 0x123feb0
  bp : w.regs[5] = 0x123ff10
  r12 : w.regs[12] = c.setWidth 64
  r13 : w.regs[13] = nameAddr c
  r14 : w.regs[14] = pos
  depth : w.regs[15] = BitVec.ofNat 64 k
  bl : w.regs[3].setWidth 8 = 0
  mem : w.ram = memStore (memStore (memStore y.ram 0x123feb8 (BitVec.ofNat 64 (8296 * c.toNat)))
    0x123fea8 (0x204f24 : Addr)) 0x123fea0 (0x123ff10 : Addr)

theorem dstNat (pos : Addr) (L : Nat) (fit : L + 1 ≤ pos.toNat) (lpos : pos.toNat ≤ 0xff) (ls : L ≤ 60) :
    ((pos - bump L) + 0x629300 : Addr).toNat = pos.toNat - L + 0x629300 := by
  have bl : (bump L).toNat = L := by rw [bump,addr_nat (by omega)]
  rw [BitVec.toNat_add,BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega),bl]
  simp only [BitVec.reduceToNat]
  omega

theorem levelCaller {c : BitVec 32} {pos : Addr} {L : Nat} {w u : View}
    (a : AtMemcpy c pos L w u) (small : c.toNat < 256) (fit : L + 1 ≤ pos.toNat)
    (lpos : pos.toNat ≤ 0xff) (ls : L ≤ 60) :
    MCaller ((pos - bump L) + 0x629300) (nameAddr c) L u := by
  have dn := dstNat pos L fit lpos ls
  have nn := nameNat c small
  refine ⟨a.pc,a.sp.trans rfl,a.dst,a.src,a.len,?_,by decide,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨by decide,by decide,fun p lo hi => by
      unfold Direct.Workspace
      simp only [BitVec.reduceToNat] at lo hi
      omega⟩
  · rw [a.mem]
    exact word64_at _ _ _
  · intro _
    refine ⟨by rw [nn]; omega,by rw [nn]; omega,fun p lo hi => ?_⟩
    rw [nn] at lo hi
    exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  · intro _
    refine ⟨by rw [dn]; omega,by rw [dn]; omega,fun p lo hi => ?_⟩
    rw [dn] at lo hi
    exact .inl ⟨by omega,by omega⟩
  · intro _
    unfold Separate
    rw [nn]
    simp only [BitVec.reduceToNat]
    omega
  · intro _
    unfold Separate
    rw [dn]
    simp only [BitVec.reduceToNat]
    omega
  · intro _
    unfold Separate
    rw [dn,nn]
    omega

theorem levelNextMem {c : BitVec 32} {pos : Addr} {L k : Nat} {v : View} (h : AfterCopy c pos L v)
    (depth : v.regs[15] = BitVec.ofNat 64 k) (two : 2 ≤ k) (most : k ≤ 256)
    (pnz : parentOf v.ram c ≠ 0) :
    SysTransition.History.Safe.Proof 14 v (fun z =>
      LoopHead (parentOf v.ram c) (pos - bump L - 1) (k-1) z ∧ z.ram = levelRam v.ram pos L) := by
  obtain ⟨sa,bl⟩ := levelBounds h
  obtain ⟨rd1,rd2⟩ := levelReads h
  have bp := h.bp
  have fit := h.fit
  have lpos := h.lpos
  have ls := h.lsmall
  have nxt := h.nxt
  have rpos := h.rpos
  have pz : (parentOf v.ram c == 0) = false := beq_eq_false_iff_ne.mpr pnz
  simp only [levelRam,slashAddr] at rd1 rd2
  have ea58 : v.regs[5] + 18446744073709551528#64 = 0x123feb8 := by rw [bp]; rfl
  have rd0 : memLoad (memStore v.ram (pos - bump L + 0x6292ff) (0x2f : BitVec 8)) 0x123feb8 64 =
      BitVec.ofNat 64 (8296 * c.toNat) := by
    rw [read_past _ _ _ _ _ (by
      unfold Separate
      rw [show (pos - bump L + 0x6292ff : Addr) = slashAddr pos L from rfl,sa]
      simp only [BitVec.reduceToNat]
      omega)]
    exact h.idx
  have rd0g : memLoad (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136184#64) 64 =
      BitVec.ofNat 64 (8296 * c.toNat) := rd0
  have rd2g : memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
      (pos - bump L - 1#64)) (BitVec.ofNat 64 (8296 * c.toNat) + 2239224#64) 32 = parentOf v.ram c := rd2
  have rd38g : memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
      (pos - bump L - 1#64)) (19136216#64) 64 = pos - bump L - 1#64 := word64_at _ _ _
  apply AvoidCert.atPc h.pc
  refine storeSlash (stamp _ _ SlotModel.ProcessRun.ip204f4b rfl sameMx) rfl h.base
    ⟨by rw [← slashAddr,sa]; omega,by rw [← slashAddr,sa]; omega,fun p lo hi => by
      rw [← slashAddr,sa] at lo hi
      exact .inl ⟨by omega,by omega⟩⟩
    (protectedVar (by unfold Separate; rw [← slashAddr,sa]; simp only [BitVec.reduceToNat]; omega)
      (by unfold Separate; rw [← slashAddr,sa]; simp only [BitVec.reduceToNat]; omega)
      (by rw [← slashAddr,sa]; omega) (by rw [← slashAddr,sa]; omega)) ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f52 rfl sameMx) with
    [h.base,Direct.Form.dec64,Direct.Form.dec_bits]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f55 rfl sameMx) with [bp]
  · slot_guard [bp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f59 rfl sameMx) with [bp,Direct.Form.read8]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f5d rfl sameMx) with
    [bp,ea58,rd0g]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f61 rfl sameMx) with
    [Direct.Form.load32,ea58,rd0g,rd2g]
  · exact parentInputs c h.small
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f67 rfl sameMx) with [nxt,rpos]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204f6a rfl sameMx)
    0x204fa6 0x204f6c (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204f6c) ?ip1 ?go1
  case ip1 =>
    have na : condHolds 7 (cmpSpec (bump L + 1#64) pos) = false :=
      notAbove _ _ (by rw [BitVec.toNat_add,bl]; simp only [BitVec.reduceToNat]; omega)
    simp only [StatusFlags.ofRFLAGS_store]
    rw [na]
    rfl
  case go1 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f6c rfl sameMx) with
    [Direct.PrepMap.test32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f6e rfl sameMx) with
    [Direct.Form.setByte,Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204f71 rfl sameMx)
    0x204fa6 0x204f73 (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204f73) ?ip2 ?go2
  case ip2 =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [testSelf]
    try simp only [testSelf']
    try simp only [trunc_zext]
    simp
    exact pnz
  case go2 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f73 rfl sameMx) with [bp,rd38g]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f77 rfl sameMx) with
    [depth,Direct.Form.dec32X,Direct.Form.unary32X,Direct.Form.dec_bits]
  all_goals try direct_normalize
  refine AvoidCert.atPc (pc := 0x204f7a) ?ipd ?god
  case ipd => first | rfl | simp
  case god =>
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204f7a rfl sameMx)
    0x204f00 0x204f7c (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204f00) ?ip3 ?go3
  case ip3 =>
    simp only [StatusFlags.ofRFLAGS_store]
    simp
    exact decNZ _ k two most
  case go3 =>
  all_goals try direct_normalize
  apply AvoidCert.done
  exact ⟨⟨by simp,by simp,by simp,by simp [h.sp],by simp [bp],
    by simp [depthSub k (by omega) (by omega),depthZext (k-1) (by omega)],
    by simp [testSelf',setccSpec,Kernel.Proofs.KernelObjects.Ramfs.low8_mergeGPR]; exact pnz⟩,
    by simp [levelRam,slashAddr]⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
