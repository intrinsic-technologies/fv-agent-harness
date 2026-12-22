import Harness.Proofs.HighMainCertPath
import Harness.Proofs.HighMainCertProtectedSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s : X86.State σ}

private theorem readHeader (h : At s 0x49ec) :
    ∃ t, ProtectedPath s t 0x4a03 ∧ gpr t 0 = 0 ∧ gpr t 7 = 0 ∧
      gpr t 6 = (dword s 8).setWidth 64 + gpr s 5 + (-46#64) ∧
      gpr t 2 = (5 - dword s 8).setWidth 64 ∧
      Code.Fixed s t := by
  obtain ⟨s0,p0,g0⟩ := (ProtectedPath.start h).edit (op := op49ec h.wide) 0x49f1 2
    5 (pinned49ec h.wide) h.ip rfl rfl
  obtain ⟨s1,p1,g1⟩ := p0.edit (op := op49f1 h.wide) 0x49f4 2
    ((dword s0 2 - dword s0 8).setWidth 64) (pinned49f1 h.wide) p0.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.edit (op := op49f4 h.wide) 0x49f7 0
    ((dword s1 8).setWidth 64) (pinned49f4 h.wide) p1.ip rfl rfl
  obtain ⟨s3,p3,g3⟩ := p2.edit (op := op49f7 h.wide) 0x49fb 6
    (gpr s2 0 + (gpr s2 5 <<< 0) + 0) (pinned49f7 h.wide) p2.ip rfl rfl
  obtain ⟨s4,p4,g4⟩ := p3.edit (op := op49fb h.wide) 0x49ff 6
    (gpr s3 6 + (-46#64)) (pinned49fb h.wide) p3.ip rfl rfl
  obtain ⟨s5,p5,g5⟩ := p4.edit (op := op49ff h.wide) 0x4a01 7
    ((dword s4 7 ^^^ dword s4 7).setWidth 64) (pinned49ff h.wide) p4.ip rfl rfl
  obtain ⟨s6,p6,g6⟩ := p5.edit (op := op4a01 h.wide) 0x4a03 0
    ((dword s5 0 ^^^ dword s5 0).setWidth 64) (pinned4a01 h.wide) p5.ip rfl rfl
  refine ⟨_, p6, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g6,g5,g4,g3,g2,g1,g0]
    simp [dword,setReg]
  · rw [g6,g5,g4,g3,g2,g1,g0]
    simp [dword,setReg]
  · simp [dword,g6,g5,g4,g3,g2,g1,g0,setReg]
  · simp [dword,g6,g5,g4,g3,g2,g1,g0,setReg]
  intro i a b c d
  rw [g6,g5,g4,g3,g2,g1,g0]
  simp only [setReg,a,b,c,d,↓reduceIte]

private theorem readQuery (h : At s 0x4a4f) :
    ∃ t, ProtectedPath s t 0x4a66 ∧ gpr t 0 = 0 ∧ gpr t 7 = 0 ∧
      gpr t 6 = (dword s 8).setWidth 64 + gpr s 15 ∧
      gpr t 2 = (if !decide ((dword s 12 - dword s 8).toNat < (dword s 14).toNat) then dword s 14 else (dword s 12 - dword s 8)).setWidth 64 ∧
      Code.Fixed s t := by
  obtain ⟨s0,p0,g0⟩ := (ProtectedPath.start h).edit (op := op4a4f h.wide) 0x4a52 2
    ((dword s 12).setWidth 64) (pinned4a4f h.wide) h.ip rfl rfl
  obtain ⟨s1,p1,g1⟩ := p0.edit (op := op4a52 h.wide) 0x4a55 2
    ((dword s0 2 - dword s0 8).setWidth 64) (pinned4a52 h.wide) p0.ip rfl rfl
  obtain ⟨s2,p2,g2,f⟩ := p1.plain (op := op4a55 h.wide) 0x4a58 (pinned4a55 h.wide) p1.ip rfl rfl
  have flag : cond s2 3 = !decide ((dword s1 2).toNat < (dword s1 14).toNat) := by
    have status : CoreTransfer.status s2 = cmpSpec (dword s1 2) (dword s1 14) := sameFlags f.flags
    rw [CoreTransfer.cond,condHolds_3,status]
    rfl
  obtain ⟨s3,p3,g3⟩ := p2.edit (op := op4a58 h.wide) 0x4a5c 2
    ((if cond s2 3 then dword s2 14 else dword s2 2).setWidth 64) (pinned4a58 h.wide) p2.ip rfl rfl
  obtain ⟨s4,p4,g4⟩ := p3.edit (op := op4a5c h.wide) 0x4a5f 6
    ((dword s3 8).setWidth 64) (pinned4a5c h.wide) p3.ip rfl rfl
  obtain ⟨s5,p5,g5⟩ := p4.edit (op := op4a5f h.wide) 0x4a62 6
    (gpr s4 6 + gpr s4 15) (pinned4a5f h.wide) p4.ip rfl rfl
  obtain ⟨s6,p6,g6⟩ := p5.edit (op := op4a62 h.wide) 0x4a64 7
    ((dword s5 7 ^^^ dword s5 7).setWidth 64) (pinned4a62 h.wide) p5.ip rfl rfl
  obtain ⟨s7,p7,g7⟩ := p6.edit (op := op4a64 h.wide) 0x4a66 0
    ((dword s6 0 ^^^ dword s6 0).setWidth 64) (pinned4a64 h.wide) p6.ip rfl rfl
  refine ⟨_, p7, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g7,g6,g5,g4,g3,g2,g1,g0]
    simp [dword,setReg]
  · rw [g7,g6,g5,g4,g3,g2,g1,g0]
    simp [dword,setReg]
  · simp [dword,g7,g6,g5,g4,g3,g2,g1,g0,setReg]
  · rw [flag] at g3
    simp [dword,g7,g6,g5,g4,g3,g2,g1,g0,setReg]
  intro i a b c d
  rw [g7,g6,g5,g4,g3,g2,g1,g0]
  simp only [setReg,a,b,c,d,↓reduceIte]

private theorem writeHeader (h : At s 0x4b37) :
    ∃ t, ProtectedPath s t 0x4b54 ∧ gpr t 0 = 1 ∧ gpr t 7 = 1 ∧
      gpr t 6 = (dword s 10).setWidth 64 + gpr s 5 + (-46#64) ∧
      gpr t 2 = (5 - dword s 10).setWidth 64 ∧
      Code.Fixed s t := by
  obtain ⟨s0,p0,g0⟩ := (ProtectedPath.start h).edit (op := op4b37 h.wide) 0x4b3c 2
    5 (pinned4b37 h.wide) h.ip rfl rfl
  obtain ⟨s1,p1,g1⟩ := p0.edit (op := op4b3c h.wide) 0x4b3f 2
    ((dword s0 2 - dword s0 10).setWidth 64) (pinned4b3c h.wide) p0.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.edit (op := op4b3f h.wide) 0x4b42 0
    ((dword s1 10).setWidth 64) (pinned4b3f h.wide) p1.ip rfl rfl
  obtain ⟨s3,p3,g3⟩ := p2.edit (op := op4b42 h.wide) 0x4b46 6
    (gpr s2 0 + (gpr s2 5 <<< 0) + 0) (pinned4b42 h.wide) p2.ip rfl rfl
  obtain ⟨s4,p4,g4⟩ := p3.edit (op := op4b46 h.wide) 0x4b4a 6
    (gpr s3 6 + (-46#64)) (pinned4b46 h.wide) p3.ip rfl rfl
  obtain ⟨s5,p5,g5⟩ := p4.edit (op := op4b4a h.wide) 0x4b4f 7
    1 (pinned4b4a h.wide) p4.ip rfl rfl
  obtain ⟨s6,p6,g6⟩ := p5.edit (op := op4b4f h.wide) 0x4b54 0
    1 (pinned4b4f h.wide) p5.ip rfl rfl
  refine ⟨_, p6, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g6,g5,g4,g3,g2,g1,g0]
    rfl
  · rw [g6,g5,g4,g3,g2,g1,g0]
    rfl
  · simp [dword,g6,g5,g4,g3,g2,g1,g0,setReg]
  · simp [dword,g6,g5,g4,g3,g2,g1,g0,setReg]
  intro i a b c d
  rw [g6,g5,g4,g3,g2,g1,g0]
  simp only [setReg,a,b,c,d,↓reduceIte]

private theorem writeBatch (h : At s 0x4b6c) :
    ∃ t, ProtectedPath s t 0x4b89 ∧ gpr t 0 = 1 ∧ gpr t 7 = 1 ∧
      gpr t 6 = (dword s 10).setWidth 64 + gpr s 8 ∧
      gpr t 2 = (if !decide ((dword s 9 - dword s 10).toNat < (dword s 14).toNat) then dword s 14 else (dword s 9 - dword s 10)).setWidth 64 ∧
      Code.Fixed s t := by
  obtain ⟨s0,p0,g0⟩ := (ProtectedPath.start h).edit (op := op4b6c h.wide) 0x4b6f 2
    ((dword s 9).setWidth 64) (pinned4b6c h.wide) h.ip rfl rfl
  obtain ⟨s1,p1,g1⟩ := p0.edit (op := op4b6f h.wide) 0x4b72 2
    ((dword s0 2 - dword s0 10).setWidth 64) (pinned4b6f h.wide) p0.ip rfl rfl
  obtain ⟨s2,p2,g2,f⟩ := p1.plain (op := op4b72 h.wide) 0x4b75 (pinned4b72 h.wide) p1.ip rfl rfl
  have flag : cond s2 3 = !decide ((dword s1 2).toNat < (dword s1 14).toNat) := by
    have status : CoreTransfer.status s2 = cmpSpec (dword s1 2) (dword s1 14) := sameFlags f.flags
    rw [CoreTransfer.cond,condHolds_3,status]
    rfl
  obtain ⟨s3,p3,g3⟩ := p2.edit (op := op4b75 h.wide) 0x4b79 2
    ((if cond s2 3 then dword s2 14 else dword s2 2).setWidth 64) (pinned4b75 h.wide) p2.ip rfl rfl
  obtain ⟨s4,p4,g4⟩ := p3.edit (op := op4b79 h.wide) 0x4b7c 6
    ((dword s3 10).setWidth 64) (pinned4b79 h.wide) p3.ip rfl rfl
  obtain ⟨s5,p5,g5⟩ := p4.edit (op := op4b7c h.wide) 0x4b7f 6
    (gpr s4 6 + gpr s4 8) (pinned4b7c h.wide) p4.ip rfl rfl
  obtain ⟨s6,p6,g6⟩ := p5.edit (op := op4b7f h.wide) 0x4b84 7
    1 (pinned4b7f h.wide) p5.ip rfl rfl
  obtain ⟨s7,p7,g7⟩ := p6.edit (op := op4b84 h.wide) 0x4b89 0
    1 (pinned4b84 h.wide) p6.ip rfl rfl
  refine ⟨_, p7, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g7,g6,g5,g4,g3,g2,g1,g0]
    rfl
  · rw [g7,g6,g5,g4,g3,g2,g1,g0]
    rfl
  · simp [dword,g7,g6,g5,g4,g3,g2,g1,g0,setReg]
  · rw [flag] at g3
    simp [dword,g7,g6,g5,g4,g3,g2,g1,g0,setReg]
  intro i a b c d
  rw [g7,g6,g5,g4,g3,g2,g1,g0]
  simp only [setReg,a,b,c,d,↓reduceIte]

private theorem writeFailureAgain (h : At s 0x4c3b) (fd : gpr s 7 = 1) :
    ∃ t, ProtectedPath s t 0x4c53 ∧ gpr t 0 = 1 ∧ gpr t 7 = 1 ∧
      gpr t 6 = (dword s 8).setWidth 64 + gpr s 5 + (-8#64) ∧
      gpr t 2 = (5 - dword s 8).setWidth 64 ∧
      Code.Fixed s t := by
  obtain ⟨s1,p1,g1⟩ := (ProtectedPath.start h).edit (op := op4c3b h.wide) 0x4c40 2
    5 (pinned4c3b h.wide) h.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.edit (op := op4c40 h.wide) 0x4c43 2
    ((dword s1 2 - dword s1 8).setWidth 64) (pinned4c40 h.wide) p1.ip rfl rfl
  obtain ⟨s3,p3,g3⟩ := p2.edit (op := op4c43 h.wide) 0x4c46 0
    ((dword s2 8).setWidth 64) (pinned4c43 h.wide) p2.ip rfl rfl
  obtain ⟨s4,p4,g4⟩ := p3.edit (op := op4c46 h.wide) 0x4c4a 6
    (gpr s3 0 + (gpr s3 5 <<< 0) + 0) (pinned4c46 h.wide) p3.ip rfl rfl
  obtain ⟨s5,p5,g5⟩ := p4.edit (op := op4c4a h.wide) 0x4c4e 6
    (gpr s4 6 + (-8#64)) (pinned4c4a h.wide) p4.ip rfl rfl
  obtain ⟨s6,p6,g6⟩ := p5.edit (op := op4c4e h.wide) 0x4c53 0
    1 (pinned4c4e h.wide) p5.ip rfl rfl
  refine ⟨_, p6, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g6,g5,g4,g3,g2,g1]
    rfl
  · rw [g6,g5,g4,g3,g2,g1]
    exact fd
  · simp [dword,g6,g5,g4,g3,g2,g1,setReg]
  · simp [dword,g6,g5,g4,g3,g2,g1,setReg]
  intro i a b c d
  rw [g6,g5,g4,g3,g2,g1]
  simp only [setReg,a,b,c,↓reduceIte]

end

private theorem widen (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]

private theorem stackAddr (x b d : Word) :
    (x.setWidth 32).setWidth 64 + b + d = bump (b + d) (x.setWidth 32).toNat := by
  rw [BitVec.add_assoc,BitVec.add_comm,widen,bump]

private theorem globalAddr (x b : Word) :
    (x.setWidth 32).setWidth 64 + b = bump b (x.setWidth 32).toNat := by
  rw [BitVec.add_comm,widen,bump]

private theorem smallCount (i : BitVec 32) (lt : i.toNat < 5) :
    ((5 : BitVec 32) - i).setWidth 64 = BitVec.ofNat 64 (min (5 - i.toNat) 4096) := by
  have eq : ((5 : BitVec 32)-i).toNat = min (5 - i.toNat) 4096 := by
    rw [BitVec.toNat_sub,show (5 : BitVec 32).toNat = 5 by rfl]
    omega
  rw [←eq,widen]

private theorem bigCount (n i b : BitVec 32) (lt : i.toNat < n.toNat) (cap : b = 4096) :
    (if !decide ((n-i).toNat < b.toNat) then b else n-i).setWidth 64 =
       BitVec.ofNat 64 (min (n.toNat - i.toNat) 4096) := by
  have eq : (n-i).toNat = n.toNat - i.toNat := by
    rw [BitVec.toNat_sub]
    have := n.isLt
    omega
  subst b
  rw [eq,show (4096 : BitVec 32).toNat = 4096 by rfl]
  by_cases h : n.toNat - i.toNat < 4096
  · rw [decide_eq_true h,Nat.min_eq_left (by omega),←eq]
    exact widen (n-i)
  · rw [decide_eq_false h,Nat.min_eq_right (by omega)]
    rfl

theorem protectedToSyscall : ProtectedToSyscall := by
  intro p s atTop regs lt
  cases p with
  | requestHead =>
    obtain ⟨t,path,a,b,c,d,k⟩ := readHeader atTop
    exact ⟨_,path,a,b,c.trans (stackAddr _ _ _),d.trans (smallCount _ lt),k⟩
  | requestData =>
    obtain ⟨t,path,a,b,c,d,k⟩ := readQuery atTop
    exact ⟨_,path,a,b,c.trans (globalAddr _ _),d.trans (bigCount _ _ _ lt regs),k⟩
  | replyHead =>
    obtain ⟨t,path,a,b,c,d,k⟩ := writeHeader atTop
    exact ⟨_,path,a,b,c.trans (stackAddr _ _ _),d.trans (smallCount _ lt),k⟩
  | replyData =>
    obtain ⟨t,path,a,b,c,d,k⟩ := writeBatch atTop
    exact ⟨_,path,a,b,c.trans (globalAddr _ _),d.trans (bigCount _ _ _ lt regs),k⟩
  | failure =>
    obtain ⟨t,path,a,b,c,d,k⟩ := writeFailureAgain atTop regs
    exact ⟨_,path,a,b,c.trans (stackAddr _ _ _),d.trans (smallCount _ lt),k⟩

theorem toSyscall : HighSys.ToSyscall := by
  intro p s top ready lt
  obtain ⟨a,path,args⟩ := protectedToSyscall (p := p) top ready lt
  exact ⟨a,path.toCertPath,args⟩

theorem portRequest : PortRequest := by
  intro p s a site arg lt area text
  have rem : p.want s ≤ (p.limit s).toNat - p.used s := Nat.min_le_left _ _
  have cap : p.want s ≤ 4096 := Nat.min_le_right _ _
  refine ⟨site, arg.syscall, arg.descriptor, ?_, ?_⟩
  · rw [arg.address, arg.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact (area.part (i := p.used s) (hi := p.want s) (by omega)).span
  · intro read
    rw [arg.address, Window.advanced area.span (Nat.le_of_lt lt)]
    exact Nat.le_trans (text read) (Nat.le_add_right _ _)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
