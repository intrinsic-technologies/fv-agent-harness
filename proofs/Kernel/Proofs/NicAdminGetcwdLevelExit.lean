import Kernel.Proofs.NicAdminGetcwdLevel
import Kernel.Proofs.NicAdminGetcwdRoot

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

theorem testBlJump {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {Q : View → Prop} {x : View}
    (s1 : S 0x204fb9 (Form.testF6 .legacy 0xc3 1)) (s2 : S 0x204fbc (Form.jcc 5 0x0b))
    (ip : x.pc = 0x204fb9) (bl : x.regs[3].setWidth 8 = 1)
    (cont : ∀ fl, AvoidCert P S n ⟨0x204fc9,x.regs,fl,x.ram⟩ Q) : AvoidCert P S (n+2) x Q := by
  refine .issue s1 ip trivial (fun _ => .nil) fun q => ?_
  refine AvoidCert.jcc s2 0x204fc9 0x204fbe (by decide +kernel) rfl (by decide) ?_ ?_
  · first
      | (show x.pc + BitVec.ofNat 64 3 = 0x204fbc; rw [ip]; rfl)
      | (simp [ip]; done)
      | (rw [← ip]; rfl)
  · refine AvoidCert.atPc (pc := 0x204fc9) ?_ (cont _)
    have c (af : Bool) : condHolds 5 (testSpec af (x.regs[3].setWidth 8) ((1 : BitVec 8).signExtend 8)) = true := by
      rw [rootTestNZ,bl]
      rfl
    have hc : condHolds 5 (StatusFlags.ofRFLAGS
        (((Form.testF6 .legacy 0xc3 1).eval x q).apply x).flags) = true := by
      change condHolds 5 (StatusFlags.ofRFLAGS ((testSpec (oracleBit q.oracle)
        (Direct.Form.ImmMode.legacy.byte 0xc3 x) ((1 : BitVec 8).signExtend 8)).store x.flags)) = true
      rw [StatusFlags.ofRFLAGS_store,bl_byte]
      exact c _
    show (if condHolds 5 (StatusFlags.ofRFLAGS
        (((Form.testF6 .legacy 0xc3 1).eval x q).apply x).flags) = true
      then (0x204fc9 : Addr) else 0x204fbe) = 0x204fc9
    rw [hc]
    rfl

structure AtEpi (pos : Addr) (L : Nat) (r : Addr) (v z : View) : Prop where
  pc : z.pc = 0x205000
  sp : z.regs[4] = 0x123feb0
  bp : z.regs[5] = 0x123ff10
  value : z.regs[0] = r
  mem : z.ram = levelRam v.ram pos L

theorem decZero (f : StatusFlags) : condHolds (5#4) (decSpec f (BitVec.ofNat 32 1)).snd = false := by
  rw [show (5#4 : BitVec 4) = 5 from rfl,condHolds_5]
  rfl

theorem testBlFall {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {Q : View → Prop} {x : View}
    {a jdest dest : Addr} {d e : BitVec 8}
    (s1 : S a (Form.testF6 .legacy 0xc3 1)) (s2 : S (a+3) (Form.jcc 5 d)) (s3 : S (a+5) (Form.jmp8 e))
    (hdj : a+3+2+d.signExtend 64 = jdest) (lowj : jdest.toNat < 2^30)
    (hf : a+3+2 = a+5) (hd : a+5+BitVec.ofNat 64 2+e.signExtend 64 = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = a) (bl : x.regs[3].setWidth 8 = 0)
    (cont : ∀ fl, AvoidCert P S n ⟨dest,x.regs,fl,x.ram⟩ Q) : AvoidCert P S (n+3) x Q := by
  refine .issue s1 ip trivial (fun _ => .nil) fun q => ?_
  refine AvoidCert.jcc s2 jdest (a+5) hdj hf lowj ?_ ?_
  · show x.pc + BitVec.ofNat 64 3 = a+3
    rw [ip]
    rfl
  · have c (af : Bool) : condHolds 5 (testSpec af (x.regs[3].setWidth 8) ((1 : BitVec 8).signExtend 8)) = false := by
      rw [rootTestNZ,bl]
      rfl
    have hc : condHolds 5 (StatusFlags.ofRFLAGS
        (((Form.testF6 .legacy 0xc3 1).eval x q).apply x).flags) = false := by
      change condHolds 5 (StatusFlags.ofRFLAGS ((testSpec (oracleBit q.oracle)
        (Direct.Form.ImmMode.legacy.byte 0xc3 x) ((1 : BitVec 8).signExtend 8)).store x.flags)) = false
      rw [StatusFlags.ofRFLAGS_store,bl_byte]
      exact c _
    refine AvoidCert.atPc (pc := a+5) ?_ ?_
    · show (if condHolds 5 (StatusFlags.ofRFLAGS
          (((Form.testF6 .legacy 0xc3 1).eval x q).apply x).flags) = true
        then jdest else a+5) = a+5
      rw [hc]
      rfl
    · exact AvoidCert.jump (len := 2) (bs := 0xeb :: immBytes 8 e) (delta := e.signExtend 64)
        s3 dest hd low rfl (cont _)

structure AtTail (pos : Addr) (L : Nat) (S P U : Addr) (v z : View) : Prop where
  pc : z.pc = 0x204fc9
  sp : z.regs[4] = 0x123feb0
  bp : z.regs[5] = 0x123ff10
  size : z.regs[2] = S
  user : z.regs[6] = U
  proc : z.regs[7] = P
  mem : z.ram = levelRam v.ram pos L

theorem levelRoot {c : BitVec 32} {pos : Addr} {L : Nat} {S P U : Addr} {v : View}
    (h : AfterCopy c pos L v) (pzero : parentOf v.ram c = 0)
    (wsz : memLoad v.ram 0x123fed0 64 = S) (wpr : memLoad v.ram 0x123fec8 64 = P)
    (wus : memLoad v.ram 0x123fec0 64 = U) :
    SysTransition.History.Safe.Proof 17 v (AtTail pos L S P U v) := by
  obtain ⟨sa,bl⟩ := levelBounds h
  obtain ⟨rd1,rd2⟩ := levelReads h
  have bp := h.bp
  have fit := h.fit
  have lpos := h.lpos
  have ls := h.lsmall
  have nxt := h.nxt
  have rpos := h.rpos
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
  have sep (a : Addr) (ha : 0x123fec0 ≤ a.toNat) (hb : a.toNat + 8 ≤ 0x123fed8) :
      memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
        (pos - bump L - 1#64)) a 64 = memLoad v.ram a 64 := by
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),
      read_past _ _ _ _ _ (by
        unfold Separate
        rw [show (pos - bump L + 6460159#64 : Addr) = slashAddr pos L from rfl,sa]
        omega)]
  have usg : memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
      (pos - bump L - 1#64)) (19136192#64) 64 = U := (sep _ (by decide) (by decide)).trans wus
  have prg : memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
      (pos - bump L - 1#64)) (19136200#64) 64 = P := (sep _ (by decide) (by decide)).trans wpr
  have szg : memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
      (pos - bump L - 1#64)) (19136208#64) 64 = S := (sep _ (by decide) (by decide)).trans wsz
  have ea50 : v.regs[5] + 18446744073709551536#64 = 0x123fec0 := by rw [bp]; rfl
  have ea48 : v.regs[5] + 18446744073709551544#64 = 0x123fec8 := by rw [bp]; rfl
  have ea40 : v.regs[5] + 18446744073709551552#64 = 0x123fed0 := by rw [bp]; rfl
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
  refine AvoidCert.atPc (pc := 0x204fa6) ?ip2 ?go2
  case ip2 =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [testSelf]
    try simp only [testSelf']
    try simp only [trunc_zext]
    simp [pzero]
  case go2 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fa6 rfl sameMx) with [bp,ea50,usg]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204faa rfl sameMx) with [bp,ea48,prg]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fae rfl sameMx) with [bp,ea40,szg]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fb2 rfl sameMx) with []
  refine testBlJump (stamp _ _ SlotModel.ProcessRun.ip204fb9 rfl sameMx)
    (stamp _ _ SlotModel.ProcessRun.ip204fbc rfl sameMx) rfl ?blv fun fl => ?_
  case blv => simp [testSelf',setccSpec,pzero,Kernel.Proofs.KernelObjects.Ramfs.low8_mergeGPR]
  all_goals try direct_normalize
  apply AvoidCert.done
  exact ⟨rfl,by simp [h.sp],by simp [bp],by simp,by simp,by simp,by simp [levelRam,slashAddr]⟩

theorem levelDeep {c : BitVec 32} {pos : Addr} {L : Nat} {S P U : Addr} {v : View}
    (h : AfterCopy c pos L v) (depth : v.regs[15] = BitVec.ofNat 64 1)
    (pnz : parentOf v.ram c ≠ 0)
    (wsz : memLoad v.ram 0x123fed0 64 = S) (wpr : memLoad v.ram 0x123fec8 64 = P)
    (wus : memLoad v.ram 0x123fec0 64 = U) :
    SysTransition.History.Safe.Proof 21 v (AtEpi pos L 0xfffffffffffffffe v) := by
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
  have sep (a : Addr) (ha : 0x123fec0 ≤ a.toNat) (hb : a.toNat + 8 ≤ 0x123fed8) :
      memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
        (pos - bump L - 1#64)) a 64 = memLoad v.ram a 64 := by
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),
      read_past _ _ _ _ _ (by
        unfold Separate
        rw [show (pos - bump L + 6460159#64 : Addr) = slashAddr pos L from rfl,sa]
        omega)]
  have usg : memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
      (pos - bump L - 1#64)) (19136192#64) 64 = U := (sep _ (by decide) (by decide)).trans wus
  have prg : memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
      (pos - bump L - 1#64)) (19136200#64) 64 = P := (sep _ (by decide) (by decide)).trans wpr
  have szg : memLoad (memStore (memStore v.ram (pos - bump L + 6460159#64) 47#8) (19136216#64)
      (pos - bump L - 1#64)) (19136208#64) 64 = S := (sep _ (by decide) (by decide)).trans wsz
  have ea50 : v.regs[5] + 18446744073709551536#64 = 0x123fec0 := by rw [bp]; rfl
  have ea48 : v.regs[5] + 18446744073709551544#64 = 0x123fec8 := by rw [bp]; rfl
  have ea40 : v.regs[5] + 18446744073709551552#64 = 0x123fed0 := by rw [bp]; rfl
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
  refine AvoidCert.atPc (pc := 0x204f7c) ?ip3 ?go3
  case ip3 =>
    simp only [StatusFlags.ofRFLAGS_store]
    simp
    exact decZero _
  case go3 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f7c rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f83 rfl sameMx) with [bp,ea50,usg]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f87 rfl sameMx) with [bp,ea48,prg]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f8b rfl sameMx) with [bp,ea40,szg]
  · slot_guard [bp]
  all_goals try direct_normalize
  refine testBlFall (jdest := 0x204fc9) (dest := 0x205000) (stamp _ _ SlotModel.ProcessRun.ip204f8f rfl sameMx)
    (stamp _ _ SlotModel.ProcessRun.ip204f92 rfl sameMx) (stamp _ _ SlotModel.ProcessRun.ip204f94 rfl sameMx)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?blv fun fl => ?_
  case blv => simp [testSelf',setccSpec,Kernel.Proofs.KernelObjects.Ramfs.low8_mergeGPR]; exact pnz
  apply AvoidCert.done
  exact ⟨rfl,by simp [h.sp],by simp [bp],by simp,by simp [levelRam,slashAddr]⟩

theorem above (a b : Addr) (h : b.toNat < a.toNat) : condHolds 7 (cmpSpec a b) = true := by
  have cf : (cmpSpec a b).CF = false := by
    change decide (a.toNat < b.toNat) = false
    exact decide_eq_false (by omega)
  have zf : (cmpSpec a b).ZF = false := by
    change (a - b == 0) = false
    rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_sub] at this
    simp only [BitVec.reduceToNat] at this
    omega
  rw [condHolds_7,cf,zf]
  rfl

theorem levelNoFit (c : BitVec 32) (pos : Addr) (L : Nat) {S P U : Addr} {w : View}
    (pc : w.pc = 0x204f24) (rax : w.regs[0] = bump L) (sp : w.regs[4] = 0x123feb0)
    (bp : w.regs[5] = 0x123ff10) (r12 : w.regs[12] = c.setWidth 64)
    (r14 : w.regs[14] = pos) (bl : w.regs[3].setWidth 8 = 0)
    (nofit : pos.toNat < (bump L + 1).toNat)
    (wsz : memLoad w.ram 0x123fed0 64 = S) (wpr : memLoad w.ram 0x123fec8 64 = P)
    (wus : memLoad w.ram 0x123fec0 64 = U) :
    SysTransition.History.Safe.Proof 13 w (fun z => z.pc = 0x205000 ∧ z.regs[4] = 0x123feb0 ∧
      z.regs[5] = 0x123ff10 ∧ z.regs[0] = 0xffffffffffffffea ∧ z.regs[2] = S ∧
      z.regs[6] = U ∧ z.regs[7] = P ∧ z.ram = w.ram) := by
  have usg : memLoad w.ram (19136192#64) 64 = U := wus
  have prg : memLoad w.ram (19136200#64) 64 = P := wpr
  have szg : memLoad w.ram (19136208#64) 64 = S := wsz
  have ea50 : w.regs[5] + 18446744073709551536#64 = 0x123fec0 := by rw [bp]; rfl
  have ea48 : w.regs[5] + 18446744073709551544#64 = 0x123fec8 := by rw [bp]; rfl
  have ea40 : w.regs[5] + 18446744073709551552#64 = 0x123fed0 := by rw [bp]; rfl
  have ab : condHolds 7 (cmpSpec (bump L + 1#64) pos) = true := above _ _ nofit
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f24 rfl sameMx) with [r12]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f27 rfl sameMx) with [rax]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f2b rfl sameMx) with [rax,r14]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204f2e rfl sameMx)
    0x204f67 0x204f30 (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204f67) ?ip1 ?go1
  case ip1 =>
    simp only [StatusFlags.ofRFLAGS_store]
    rw [ab]
    rfl
  case go1 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f67 rfl sameMx) with [rax,r14]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204f6a rfl sameMx)
    0x204fa6 0x204f6c (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204fa6) ?ip2 ?go2
  case ip2 =>
    simp only [StatusFlags.ofRFLAGS_store]
    rw [ab]
    rfl
  case go2 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fa6 rfl sameMx) with [bp,ea50,usg]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204faa rfl sameMx) with [bp,ea48,prg]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fae rfl sameMx) with [bp,ea40,szg]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fb2 rfl sameMx) with []
  all_goals try direct_normalize
  refine testBlFall (jdest := 0x204fc9) (dest := 0x205000) (stamp _ _ SlotModel.ProcessRun.ip204fb9 rfl sameMx)
    (stamp _ _ SlotModel.ProcessRun.ip204fbc rfl sameMx) (stamp _ _ SlotModel.ProcessRun.ip204fbe rfl sameMx)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?blv fun fl => ?_
  case blv => simpa using bl
  apply AvoidCert.done
  exact ⟨rfl,by simp [sp],by simp [bp],by simp,by simp,by simp,by simp,rfl⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
