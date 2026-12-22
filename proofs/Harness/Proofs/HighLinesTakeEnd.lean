import Harness.Proofs.HighLinesPending
import Harness.Proofs.ServiceHttpTakeEnd
import Harness.Proofs.ServiceSecureReadBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath CertStep ProtectedWalk SafeReturn)
open Transport.HighLines (bufferStep fixedStep ReturnPath returnStep)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] {s t u : X86.State σ} {xs : Bytes}
    {n : Nat} {ra bp : Word} {c : UInt8}

theorem takeGuard (p : Saved s 0x2368 0 [bp,ra]) :
    ∃ t, ProtectedPath s t (if badCount (dword s 0) then 0x239a else 0x237c) ∧
      Bank t 0 [ra] ∧ stackPtr t = stackPtr s + 8 ∧ gpr t 5 = bp ∧
      gpr t 1 = 0xffffffff ∧ Keep s t [1,2,4,5] := by
  have h := savedAt p
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2368 h.wide) 0x236e 2
    (((gpr s 0 + (-0x4001#64)).setWidth 32).setWidth 64) (pinned2368 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op236e h.wide) 0x2373 1 0xffffffff
    (pinned236e h.wide) pa.ip rfl rfl
  obtain ⟨a',pc,gc,e⟩ := pb.plain (op := op2373 h.wide) 0x2379
    (pinned2373 h.wide) pb.ip rfl rfl
  have sp : stackPtr a' = stackPtr s := by change gpr a' 4 = _; rw [gc,gb,ga]; rfl
  have q : Saved a' 0x2379 0 [bp,ra] :=
    ⟨pc.mapped,pc.wide,pc.ready,pc.ip,p.bank.same sp pc.mem⟩
  obtain ⟨d,pd,r⟩ := restore q 0x237a 5 1 (pinned2379 h.wide)
    (op2379 h.wide).step (op2379 h.wide).writes rfl
  have edger := CertStep.ofStep (savedAt q) (op2379 h.wide)
    ⟨q.rip,q.bank.used.1⟩ (pinned2379 h.wide) (by decide)
    (by rw [pd.rip]; decide) r.step
  obtain ⟨_,ef,_⟩ := Ops.actual (i := op2379 h.wide) (pinned2379 h.wide)
    q.mapped q.ready ⟨q.rip,q.bank.used.1⟩ r.step
  have before : ProtectedPath s d 0x237a :=
    ⟨⟨savedAt pd,pc.walk.join (.one edger),r.mem.trans pc.mem⟩,
      pc.safe.join (fixedStep edger pd.rip r.mem)⟩
  obtain ⟨t,pt,gt⟩ := before.branch (op := op237a h.wide) 0x239a 0x237c 2
    (pinned237a h.wide) pd.rip rfl rfl
  have f : CoreTransfer.status a' = cmpSpec (dword b 2) 0xffffc000 := sameFlags e.flags
  have g : CoreTransfer.status d = CoreTransfer.status a' :=
    ef.agrees.agree .flags (by change _ ∉ [Component.reg 5,.reg 4,.rip]; decide) rfl
  have diff : dword b 2 = dword s 0 - 0x4001 := by
    rw [dword,gb,ga]
    change (((gpr s 0 + (-0x4001#64)).setWidth 32).setWidth 64).setWidth 32 = _
    rw [low32,BitVec.setWidth_add _ _ (by decide),BitVec.sub_eq_add_neg]; rfl
  rw [CoreTransfer.cond,condHolds_2,g,f,Refine.cmpSpec_CF,diff] at pt
  simp only [decide_eq_true_eq] at pt
  change ProtectedPath s t (if (dword s 0 - 0x4001).toNat < 0xffffc000 then _ else _) at pt
  simp only [refillTest] at pt
  refine ⟨t,pt,pd.bank.same (congrFun gt 4) (pt.mem.trans before.mem.symm),
    (congrFun gt 4).trans (by change stackPtr d = _; rw [r.rsp,sp]; rfl),by rw [gt,r.set],
    by rw [gt,r.keep 1 (by decide),gc,gb]; rfl,?_⟩
  intro j off
  rw [gt,r.keep j (by simp at off ⊢; exact off.2.2),gc,gb,ga]
  simp at off
  simp [setReg,off]

structure TakeEnd (s t : X86.State σ) (ra : Word) : Prop where
  path : ReturnPath s t
  ready : ReadyToStep t
  rip : t.RIP = ra
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  mem : t.external = s.external
  result : gpr t 0 = (dword s 1).setWidth 64

theorem takeEnd (p : Saved s 0x239a n [ra]) (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra) :
    ∃ t, TakeEnd s t ra := by
  have h := savedAt p
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op239a h.wide) 0x239c 0
    ((dword s 1).setWidth 64) (pinned239a h.wide) h.ip rfl rfl
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have q : Saved a 0x239c n [ra] :=
    ⟨pa.mapped,pa.wide,pa.ready,pa.ip,p.bank.same sp pa.mem⟩
  obtain ⟨t,r⟩ := done q limit (pinned239c h.wide)
  have edge := CertStep.ofStep (savedAt q) (op239c h.wide)
    ⟨⟨q.rip,q.bank.used.1⟩,by rw [q.bank.top]; exact limit⟩ (pinned239c h.wide)
    (by decide) (by rw [r.rip,q.bank.top]; exact safe.edge _) r.step
  refine ⟨t,(returnStep edge r.mem).before pa.safe,r.ready,r.rip.trans q.bank.top,by rw [r.rsp,sp],
    ?_,r.mem.trans pa.mem,by rw [r.keep 0 (by decide),ga]; rfl⟩
  intro j hj
  have off := (show ∀ j ∈ preserved, j ∉ ([4] : List Reg) ∧ j ≠ 0 by decide) j hj
  rw [r.keep j off.1,ga,setReg,ite_eq_right off.2]

structure Emitted (s t : X86.State σ) (ra : Word) (c : UInt8) (xs : Bytes) : Prop where
  path : ReturnPath s t
  ready : ReadyToStep t
  rip : t.RIP = ra
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  change : Binary.Change s t atPtr.toNat (atPtr.toNat+4)
  pending : ReadAhead t xs
  result : gpr t 0 = c.toBitVec.setWidth 64

theorem emitReturn [Separate σ] (p : Saved s 0x2384 n [ra]) (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (write : DataWritable s atPtr 4) (r : InputTail s (dword s 0) (c :: xs)) :
    ∃ t, Emitted s t ra c xs := by
  obtain ⟨a,walk,h,keep,ch,tail,out⟩ := emitByte (savedAt p) write r
  have sp : stackPtr a = stackPtr s := keep 4 (by decide)
  have q : Saved a 0x239a n [ra] :=
    ⟨h.mapped,h.wide,h.ready,h.ip,p.bank.next sp ch
      (Nat.le_trans (by decide : atPtr.toNat + 4 ≤ floor) p.bank.free.low)⟩
  obtain ⟨t,ret⟩ := takeEnd q limit safe
  refine ⟨t,ret.path.before walk,ret.ready,ret.rip,by rw [ret.sp,sp],?_,
    ch.then (.still ret.mem),?_,?_⟩
  · intro j hj
    exact (ret.kept j hj).trans (keep j ((show ∀ k ∈ preserved, k ∉ ([0,1] : List Reg)
      by decide) j hj))
  · have atEq : current t = current a := by rw [current,ret.mem]; rfl
    rw [ReadAhead,atEq]
    exact tail.same ret.mem
  · rw [ret.result,dword,out]
    exact (show ∀ b : UInt8, ((b.toBitVec.setWidth 64).setWidth 32).setWidth 64 =
      b.toBitVec.setWidth 64 by decide) c

omit [StackModel σ] in
theorem resetCursor [Separate σ] (p : Saved s 0x237c 0 [ra]) (space : BlockSpace s)
    (len : (dword s 0).toNat = xs.length) (bound : xs.length ≤ 16384)
    (data : Resident s.external inBuf xs) :
    ∃ t, Saved t 0x2384 0 [ra] ∧ ProtectedWalk s t ∧ Binary.Change s t endPtr.toNat (endPtr.toNat+4) ∧
      stackPtr t = stackPtr s ∧ Kept s t ∧ InputTail t (dword t 0) xs := by
  obtain ⟨a,pa,st⟩ := (savedAt p).store (op := op237c p.wide) 0x2382 endPtr (dword s 0)
    space.writeEnd (by decide) (pinned237c p.wide) ⟨p.rip,space.writeEnd⟩ rfl rfl
  have edge := CertStep.ofStep (savedAt p) (op237c p.wide) ⟨p.rip,space.writeEnd⟩
    (pinned237c p.wide) (by decide) (by rw [pa.ip]; decide) st.next
  obtain ⟨t,pt,gt⟩ := (ProtectedPath.start pa).edit (op := op2382 p.wide) 0x2384 0
    ((dword a 0 ^^^ dword a 0).setWidth 64) (pinned2382 p.wide) pa.ip rfl rfl
  rw [BitVec.xor_self] at gt
  have zero : dword t 0 = 0 := by rw [dword,gt]; rfl
  have end_ : (blockEnd t).toNat = xs.length := by
    rw [blockEnd,pt.mem,readBack st rfl (by decide),len]
  have ch := st.change.then (.still pt.mem)
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [gt,st.regs]; rfl
  refine ⟨t,⟨pt.mapped,pt.wide,pt.ready,pt.ip,p.bank.next sp ch
    (Nat.le_trans (by decide : endPtr.toNat + 4 ≤ floor) p.bank.free.low)⟩,
    (bufferStep edge pa.ip st.change).join pt.safe,ch,sp,?_,⟨by rw [zero,end_]; simp,
    by rw [end_]; exact bound,?_⟩⟩
  · intro j hj
    rw [gt,st.regs,setReg,ite_eq_right ((show ∀ j ∈ preserved, j ≠ 0 by decide) _ hj)]
  · rw [zero,show (0 : BitVec 32).toNat = 0 by rfl,bump_zero]
    exact ⟨fun i lt => ch.read (space.bytes i (by omega)),ch.resident data
      (Nat.le_trans (Nat.add_le_add_left bound _) (by decide)) (by decide)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
