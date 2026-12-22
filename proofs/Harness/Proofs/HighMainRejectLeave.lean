import Harness.Proofs.HighMainRejectEraseCall
import Harness.Proofs.HighMainRejectSpec
import Harness.Proofs.HighMainFrameProtectedSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (srcEnd)
open Code (access accessSize)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s : Slot.CPU}

theorem finalErase (body : EraseBody) (p : CleanFrame s 0x4bd3) (space : WritableRange s access accessSize)
    (above : srcEnd + 16 ≤ (stackPtr s).toNat) :
    ∃ t, Cleaned s t 0x4be4 access accessSize ∧ AccessWipe s t := by
  have h := cleanAt p
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4bd3 h.wide) 0x4bda 7 access
    (pinned4bd3 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4bda h.wide) 0x4bdf 6 0x40c
    (pinned4bda h.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga]; rfl
  obtain ⟨v,call⟩ := pb.forget.call sp p.bank.room 0x18cc 0x4be4 0xffffcce8
    (pinned4bdf h.wide) rfl rfl (by decide)
  have keep : Kept s b := by
    intro r hr
    have off := (show ∀ r ∈ preserved, r ≠ 6 ∧ r ≠ 7 by decide) r hr
    rw [gb,ga]
    simp only [setReg,off.1,off.2,↓reduceIte]
  have slot : DataWritable b (pushAddr b) 8 := by
    have same : pushAddr b = pushAddr s := congrArg (fun w : Word => w - 8) sp
    rw [same]
    exact p.bank.room.of_external_eq pb.mem
  have step := CertStep.ofStep pb.toAt (op4bdf h.wide) ⟨pb.ip,slot⟩
    (pinned4bdf h.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact wipeAccess body p pb sp keep (by rw [gb,ga]; rfl) (by rw [gb]; rfl)
    call step space above

theorem failureErase (body : EraseBody) (p : CleanFrame s 0x4c22) (space : WritableRange s access accessSize)
    (above : srcEnd + 16 ≤ (stackPtr s).toNat) :
    ∃ t, Cleaned s t 0x4c33 access accessSize ∧ AccessWipe s t := by
  have h := cleanAt p
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4c22 h.wide) 0x4c29 7 access
    (pinned4c22 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4c29 h.wide) 0x4c2e 6 0x40c
    (pinned4c29 h.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga]; rfl
  obtain ⟨v,call⟩ := pb.forget.call sp p.bank.room 0x18cc 0x4c33 0xffffcc99
    (pinned4c2e h.wide) rfl rfl (by decide)
  have keep : Kept s b := by
    intro r hr
    have off := (show ∀ r ∈ preserved, r ≠ 6 ∧ r ≠ 7 by decide) r hr
    rw [gb,ga]
    simp only [setReg,off.1,off.2,↓reduceIte]
  have slot : DataWritable b (pushAddr b) 8 := by
    have same : pushAddr b = pushAddr s := congrArg (fun w : Word => w - 8) sp
    rw [same]
    exact p.bank.room.of_external_eq pb.mem
  have step := CertStep.ofStep pb.toAt (op4c2e h.wide) ⟨pb.ip,slot⟩
    (pinned4c2e h.wide) (by decide) (by rw [call.rip]; decide) call.step
  exact wipeAccess body p pb sp keep (by rw [gb,ga]; rfl) (by rw [gb]; rfl)
    call step space above

private theorem exitPath (h : At s 0x13) :
    ∃ t, ProtectedPath s t 0x1b ∧ gpr t 0 = 25 ∧ gpr t 7 = (dword s 0).signExtend 64 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op13 h.wide) 0x16 7
    ((dword s 0).signExtend 64) (pinned13 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op16 h.wide) 0x1b 0 25
    (pinned16 h.wide) pa.ip rfl rfl
  exact ⟨t,pt,by rw [gt]; rfl,by rw [gt,ga]; rfl⟩

theorem protectedLeave (body : EraseBody) (frame : ProtectedFrame) : ProtectedLeave := by
  intro root s rc h
  have f := h.frame
  have high : 0x103ef1000 + 48 ≤ (stackPtr s).toNat := f.high
  have input : CleanFrame s 0x4bd3 := f.saved h.here (by decide)
  obtain ⟨a,clean,wipe⟩ := finalErase body input h.writable (Nat.le_trans (by decide) f.high)
  obtain ⟨_,left,right⟩ := clean.patch
  have above : access.toNat + accessSize + 16 ≤ (stackPtr s).toNat :=
    Nat.le_trans (by decide) f.high
  have lo : floor ≤ access.toNat := by decide
  have dist := f.dist
  have saved := (f.frame.move left (by omega)).move right (by omega)
  obtain ⟨u,ret,returnPath⟩ := frame.epilogue (root := root) (cleanAt clean.frame)
    (by rw [clean.rsp,f.ptr]) (by rw [clean.rsp]; omega)
    (by rw [clean.rsp]; exact saved) (Nat.lt_of_lt_of_le (by decide) input.wide)
  have pc : At u 0x13 := by
    refine ⟨?_,ret.ready,input.wide,ret.target⟩
    intro n lt
    rw [ret.same]
    exact clean.frame.mapped n lt
  obtain ⟨t,path,nr,arg⟩ := exitPath pc
  have status : dword u 0 = dword s 13 := by
    rw [dword,ret.result,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    exact clean.saved.d _ (by decide)
  have same := path.mem.trans ret.same
  refine ⟨t,wipe.append (returnPath.join path.safe) (.same same),path.toAt,nr,?_,
    by rw [same]; exact clean.zeroed,?_,?_⟩
  · rw [arg,status,dword,h.value]
    apply congrArg (BitVec.signExtend 64)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]; omega
  · apply Code.ClearPage.move (s := s) h.page
    intro x l r
    rw [same,right.other _ (.inr (Nat.le_trans (by decide) l)),left.other _ (.inl (by omega))]
  · intro i lt
    have addr := Code.arenaAddress lt
    rw [same,right.other _ (.inl (Nat.lt_of_lt_of_le addr (by decide))),left.other _ (.inl (by omega))]
    exact h.arena _ lt

theorem leave (protectedExit : ProtectedLeave) : Leave := by
  intro root s rc h
  obtain ⟨t,wipe,done⟩ := protectedExit h
  exact ⟨t,wipe.cert,done⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
