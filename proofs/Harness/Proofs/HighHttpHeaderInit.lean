import Harness.Proofs.HighHttpParts

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Ulib (cByte byteEq)

variable {s t u : Slot.CPU} {n k i j : Nat} {h : Fields} {xs ys : Bytes} {env : Origin}

theorem initHeadersCert (q : FrameAt s 0x1c29) (out : slot64 s 88 = rawPtr) :
    ∃ t, LocalPath s t 0x1c5c 56 ∧ HeaderTop t 0 ⟨false,none,false⟩ := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1c29 p.wide) 0x1c30 15 (pcAt 0x2742a)
    (pinned1c29 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1c30 p.wide) 0x1c37 3 (pcAt 0x272f4)
    (pinned1c30 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1c37 p.wide) 0x1c39 0
    ((dword b 0 ^^^ dword b 0).setWidth 64) (pinned1c37 p.wide) pb.ip rfl rfl
  rw [BitVec.xor_self] at gc
  have start : LocalPath s c 0x1c39 0 := .path q pc
    (by change gpr c 4 = _; rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have flags : FlagSlots c (slot32 c 72) (slot32 c 44) (slot32 c 48) (slot32 c 52) (slot64 c 64) :=
    ⟨(start.slot q 88).2.trans out,rfl,rfl,rfl,rfl,rfl⟩
  have zero : gpr c 0 = 0 := by rw [gc]; rfl
  obtain ⟨d,wd⟩ := writeCell start.here (op := op1c39 p.wide) 0x1c3d 64 (gpr c 0)
    (pinned1c39 p.wide) ⟨pc.ip,start.here.write 64 8⟩ rfl rfl
  have fd := Pending.putLength start.here flags wd.put
  rw [zero] at fd
  have pd := wd.run.here.point.here
  obtain ⟨e,pe,ge⟩ := (ProtectedPath.start pd).edit (op := op1c3d p.wide) 0x1c40 13
    ((dword d 13 ^^^ dword d 13).setWidth 64) (pinned1c3d p.wide) pd.ip rfl rfl
  rw [BitVec.xor_self] at ge
  have step : LocalPath d e 0x1c40 0 := .path wd.run.here pe
    (by change gpr e 4 = _; rw [ge]; rfl) (by rw [ge]; rfl)
  have fe := fd.move wd.run.here step.ch (Nat.le_refl _) step.bp
  obtain ⟨f,wf⟩ := writeCell step.here (op := op1c40 p.wide) 0x1c47 72 (0#32)
    (pinned1c40 p.wide) ⟨pe.ip,step.here.write 72 4⟩ rfl rfl
  have ff := Pending.putIdentity step.here fe wf.put
  obtain ⟨g,wg⟩ := writeCell wf.run.here (op := op1c47 p.wide) 0x1c4e 44 (0#32)
    (pinned1c47 p.wide) ⟨wf.run.here.point.rip,wf.run.here.write 44 4⟩ rfl rfl
  have fg := Pending.putChunked wf.run.here ff wg.put
  obtain ⟨u,wu⟩ := writeCell wg.run.here (op := op1c4e p.wide) 0x1c55 52 (0#32)
    (pinned1c4e p.wide) ⟨wg.run.here.point.rip,wg.run.here.write 52 4⟩ rfl rfl
  have fu := Pending.putCounted wg.run.here fg wu.put
  obtain ⟨t,wt⟩ := writeCell wu.run.here (op := op1c55 p.wide) 0x1c5c 48 (0#32)
    (pinned1c55 p.wide) ⟨wu.run.here.point.rip,wu.run.here.write 48 4⟩ rfl rfl
  have prev := ((start.widen 56).then (wd.run.widen 56)).then (step.widen 56)
  have body := ((wf.run.widen 56).then wg.run).then (wu.run.widen 56)
  have regs : gpr t = gpr e := by rw [wt.put.regs,wu.put.regs,wg.put.regs,wf.put.regs]
  exact ⟨t,(prev.then body).then (wt.run.widen 56),Pending.putJson wu.run.here fu wt.put,
    by rw [dword,regs,ge]; rfl,
    ⟨by rw [regs,ge,wd.put.regs,gc,gb,ga]; rfl,by rw [regs,ge,wd.put.regs,gc,gb]; rfl⟩,
    by intro m no; cases no⟩

theorem fieldLineResultCert (p : At s 0x1c61) {ans : Option Bytes}
    (out : gpr s 0 = if ans.isSome then 1 else 0) :
    ∃ t, ProtectedPath s t (if ans.isSome then 0x1c69 else 0x2161) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op1c61 p.wide) 0x1c63
    (pinned1c61 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1c63 p.wide) 0x2161 0x1c69 4
    (pinned1c63 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,dword,out] at pt
  exact ⟨t,by cases ans <;> exact pt,gt.trans ga⟩

theorem headerBlankCert (p : At s 0x1c69) (data : LineData s xs ys k) :
    ∃ t, ProtectedPath s t (if xs = [] then 0x2079 else 0x1c76) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op1c69 p.wide) 0x1c70
    (pinned1c69 p.wide) ⟨p.ip,(cByte data.src).1⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1c70 p.wide) 0x2079 0x1c76 4
    (pinned1c70 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external (lineBuf+0) 8) 0 :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,(cByte data.src).2,byteEq] at pt
  refine ⟨t,?_,gt.trans ga⟩
  cases xs with
  | nil => exact pt
  | cons x xs =>
    have nz : x ≠ 0 := fun e => data.src.clean (List.mem_cons.mpr (.inl e.symm))
    rw [List.headD_cons,decide_eq_false nz] at pt
    exact pt

theorem advanceHeaderCert (q : FrameAt s 0x2060) (a : Pending s n h) (bound : n < 128) :
    ∃ t, LocalPath s t (if n+1 = 128 then 0x2074 else 0x1c5c) 0 ∧ HeaderTop t (n+1) h := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op2060 p.wide) 0x2064 13
    ((slot32 s 68).setWidth 64) (pinned2060 p.wide) ⟨p.ip,q.read 68 4⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op2064 p.wide) 0x2067 13 ((dword b 13 + 1).setWidth 64)
    (pinned2064 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op2067 p.wide) 0x206e
    (pinned2067 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op206e p.wide) 0x1c5c 0x2074 5
    (pinned206e p.wide) pd.ip rfl rfl
  have old : dword b 13 = BitVec.ofNat 32 n := by rw [dword,gb,a.index]; exact Http.Cpu.low32 _
  have current : dword c 13 = BitVec.ofNat 32 (n+1) := by
    rw [dword,gc,old,BitVec.ofNat_add]; exact Http.Cpu.low32 _
  have f : CoreTransfer.status d = cmpSpec (dword c 13) 128 := sameFlags e.flags
  have eq : (dword c 13 == 128) = decide (n+1 = 128) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,current,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; rfl
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,eq] at pt
  have site : (if !decide (n+1 = 128) then 0x1c5c else 0x2074 : Nat) =
      (if n+1 = 128 then 0x2074 else 0x1c5c) := by simp
  rw [site] at pt
  have kept : Keep s t [13] := by
    intro j off
    rw [gt,gd,gc,gb]; simp at off; simp [setReg,off]
  have step : LocalPath s t (if n+1 = 128 then 0x2074 else 0x1c5c) 0 :=
    .path q pt (kept 4 (by decide)) (kept 5 (by decide))
  exact ⟨t,step,a.slots.move q step.ch (Nat.le_refl _) step.bp,by rw [dword,gt,gd]; exact current,
    ⟨(kept 15 (by decide)).trans a.ptr.first,(kept 3 (by decide)).trans a.ptr.second⟩,a.valid⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
