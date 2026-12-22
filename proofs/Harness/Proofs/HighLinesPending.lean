import Harness.Proofs.ServiceHttpPending
import Harness.Proofs.HighLinesGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath CertStep ProtectedWalk SafeReturn)
open Transport.HighLines (bufferStep)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {xs : Bytes}
    {i j n lo hi : Nat} {ra : Word} {idx : BitVec 32} {c : UInt8}

theorem takeStart (h : At s 0x2345) (space : BlockSpace s) (r : ReadAhead s xs) :
    ∃ t, ProtectedPath s t (if xs = [] then 0x2353 else 0x2384) ∧
      gpr t = setReg (gpr s) 0 ((current s).setWidth 64) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2345 h.wide) 0x234b 0 ((current s).setWidth 64)
    (pinned2345 h.wide) ⟨h.ip,space.readAt⟩ rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op234b h.wide) 0x2351 (pinned234b h.wide)
    ⟨pa.ip,space.readEnd.of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op2351 h.wide) 0x2384 0x2353 5
    (pinned2351 h.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (dword a 0) (blockEnd a) := sameFlags e.flags
  have eax : dword a 0 = current s := by rw [dword,ga]; exact low32 _
  have end_ : blockEnd a = blockEnd s := by rw [blockEnd,pa.mem]; rfl
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,eax,end_] at pt
  have guard : (current s == blockEnd s) = decide (xs = []) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,r.endTest]
  rw [guard] at pt
  have site : (if !decide (xs = []) then 0x2384 else 0x2353 : Nat) =
      (if xs = [] then 0x2353 else 0x2384) := by simp
  rw [site] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga)⟩

private theorem indexed (h : At s 0x238d) (eax : dword s 0 = idx)
    (src : ByteSource s (bump inBuf idx.toNat) (c :: xs)) :
    ∃ t, ProtectedPath s t 0x239a ∧ Keep s t [0,1] ∧ gpr t 1 = c.toBitVec.setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op238d h.wide) 0x2394 1 inBuf
    (pinned238d h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op2394 h.wide) 0x2396 0 ((dword a 0).setWidth 64)
    (pinned2394 h.wide) pa.ip rfl rfl
  have index : dword a 0 = idx := by rw [dword,ga]; exact eax
  have addr : gpr b 0 + (gpr b 1 <<< (0 : Nat)) + 0 = bump inBuf idx.toNat := by
    rw [gb,index,ga,BitVec.shiftLeft_zero]
    change idx.setWidth 64 + inBuf + 0#64 = _
    rw [BitVec.add_zero,BitVec.add_comm,bump,BitVec.ofNat_toNat]
  have read := (src.read 0 (by simp)).of_external_eq pb.mem
  have val := resident8 src.data 0 (by simp)
  rw [bump_zero] at read val
  rw [← addr] at read
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op2396 h.wide) 0x239a 1
    ((memLoad b.external (gpr b 0 + (gpr b 1 <<< (0 : Nat)) + 0) 8).setWidth 64)
    (pinned2396 h.wide) ⟨pb.ip,read⟩ rfl rfl
  refine ⟨t,pt,?_,by rw [gt,addr,pb.mem,val]; rfl⟩
  intro j off
  simp at off
  rw [gt,gb,ga]
  simp [setReg,off]

variable [Separate σ]

theorem emitByte (h : At s 0x2384) (w : DataWritable s atPtr 4)
    (r : InputTail s (dword s 0) (c :: xs)) :
    ∃ t, ProtectedWalk s t ∧ At t 0x239a ∧ Keep s t [0,1] ∧
      Binary.Change s t atPtr.toNat (atPtr.toNat+4) ∧ ReadAhead t xs ∧
      gpr t 1 = c.toBitVec.setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2384 h.wide) 0x2387 1
    (((gpr s 0 + 1).setWidth 32).setWidth 64) (pinned2384 h.wide) h.ip rfl rfl
  have next : dword a 1 = dword s 0 + 1 := by
    rw [dword,ga]
    change (((gpr s 0 + 1).setWidth 32).setWidth 64).setWidth 32 = _
    rw [low32,BitVec.setWidth_add _ _ (by decide)]; rfl
  obtain ⟨b,pb,st⟩ := pa.toAt.store (op := op2387 h.wide) 0x238d atPtr (dword a 1)
    (w.of_external_eq pa.mem) (by decide) (pinned2387 h.wide)
    ⟨pa.ip,w.of_external_eq pa.mem⟩ rfl rfl
  have edge := CertStep.ofStep pa.toAt (op2387 h.wide) ⟨pa.ip,w.of_external_eq pa.mem⟩
    (pinned2387 h.wide) (by decide) (by rw [pb.ip]; decide) st.next
  have ch := (Binary.Change.still pa.mem).then st.change
  have bound := r.bound
  have size := r.size
  rw [List.length_cons] at size
  have addr : (bump inBuf (dword s 0).toNat).toNat = inBuf.toNat + (dword s 0).toNat := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat,
      show inBuf.toNat = 0x10016067c by rfl] <;> omega
  have cut : inBuf.toNat + 16384 = atPtr.toNat := by decide
  have src := r.src.move ch (by rw [List.length_cons]; omega) (by decide)
  have eax : dword b 0 = dword s 0 := by rw [dword,st.regs,ga]; rfl
  obtain ⟨t,pt,kt,out⟩ := indexed pb eax src
  have idx : (current t).toNat = (dword s 0).toNat+1 := by
    rw [current,pt.mem,readBack st rfl (by decide),next,BitVec.toNat_add_of_lt] <;>
      simp only [show (1 : BitVec 32).toNat = 1 by rfl] <;> omega
  have end_ : blockEnd t = blockEnd s := by
    rw [blockEnd,pt.mem]; exact loadAbove ch _ _ (by decide) (by decide)
  refine ⟨t,pa.safe.join ((bufferStep edge pb.ip st.change).join pt.safe),pt.toAt,?_,ch.then (.still pt.mem),
    ⟨by rw [idx,end_]; omega,by rw [end_]; exact bound,?_⟩,out⟩
  · intro j off
    rw [kt j off,st.regs,ga]
    simp at off
    simp [setReg,off]
  · rw [idx,bump_add]
    have tail : ByteSource b (bump (bump inBuf (dword s 0).toNat) 1) xs :=
      src.drop (i := 1) (by simp)
    exact ⟨fun i lt => (tail.read i lt).of_external_eq pt.mem,by rw [pt.mem]; exact tail.data⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
