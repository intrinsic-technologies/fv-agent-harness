import Harness.Proofs.ProcessResultsRunSpec
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure
open ToolsEffects (body1c35 body1c35Found body1e7f body1e7fFound body2000 body2000Found)
variable {s t u origin : CPU} {a : Tools.Action} {f : Frame}
private theorem at1d2f (h : ToolsTrace.Cursor body1c35 origin s 0x1d2f) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d33 ∧
      gpr t = gpr s ∧
      cond t 4 = ((gpr s 0) == (0xfffffffffffffff5#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d33
    (cmp_r64_imm8_effect_step 0x100001d2f 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001d2f 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0xfffffffffffffff5#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem at1d33 (h : ToolsTrace.Cursor body1c35 origin s 0x1d33) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 4 then 0x1d20 else 0x1d35) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1d20 else 0x1d35)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d33) (jcc_rel8_effect_step 0x100001d33 4 0xeb) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d33) (jcc_rel8_effect_exact 0x100001d33 4 0xeb) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1d20 else pcAt 0x1d35) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem waitRetry (h : Binary.Site body1c35 s 0x1d2f) :
    ∃ t, ToolsTrace.Cursor body1c35 s t (if ((gpr s 0) == (0xfffffffffffffff5#64)) then 0x1d20 else 0x1d35) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1d2f h.tracked
  obtain ⟨t,pt,et⟩ := at1d33 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at1d35 (h : ToolsTrace.Cursor body1c35 origin s 0x1d35) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d38 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 0) == (gpr s 14)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d38
    (cmp_r64_r64_effect_step 0x100001d35 0x4c 0xf0 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001d35 0x4c 0xf0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (gpr s 14) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem at1d38 (h : ToolsTrace.Cursor body1c35 origin s 0x1d38) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 5 then 0x2000 else 0x1d3e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x2000 else 0x1d3e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d38) (jcc_rel32_effect_step 0x100001d38 5 0x2c2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d38) (jcc_rel32_effect_exact 0x100001d38 5 0x2c2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x2000 else pcAt 0x1d3e) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem wrongPid (h : Binary.Site body1c35 s 0x1d35) :
    ∃ t, ToolsTrace.Cursor body1c35 s t (if !((gpr s 0) == (gpr s 14)) then 0x2000 else 0x1d3e) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1d35 h.tracked
  obtain ⟨t,pt,et⟩ := at1d38 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem reapDecision (p : Binary.Site body1c35 s 0x1d2f) :
    ∃ t, ToolsTrace.Cursor body1c35 s t
      (if gpr s 0 = -11 then 0x1d20 else if gpr s 0 = gpr s 14 then 0x1d3e else 0x2000) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ea⟩ := waitRetry p
  simp only [show (0xfffffffffffffff5#64) = -11 by decide,beq_iff_eq] at pa
  by_cases again : gpr s 0 = -11
  · rw [ite_eq_left again] at pa ⊢
    exact ⟨a,pa,ea⟩
  rw [ite_eq_right again] at pa ⊢
  obtain ⟨t,pt,et⟩ := wrongPid pa.toSite
  simp only [ea,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not] at pt
  exact ⟨t,pa.join pt,et.trans ea⟩

variable {r : KernelRun} {k n i j pc next : Nat} {live : Live} {es : List ResultIO.Event}

theorem Parent.after {c : Region} (h : Parent a s t pc)
    (p : ToolsTrace.Cursor c t u next) (regs : gpr u = gpr t) :
    Parent a s u next := by
  have sp : stackPtr u = stackPtr t := congrFun regs 4
  refine ⟨h.toSavedSlots.trans (.same sp p.mem),p.ready,p.rip,h.buf.same p.mem,?_,?_⟩
  · rw [regs,sp,h.bp]
  · rw [p.mem]; exact h.path

theorem Parent.statusPtr (entry : Entry s f a) (h : Parent a s t pc) :
    let x := gpr t 5 + (-128#64)
    x.toNat = (stackPtr s).toNat + 64 ∧ x.toNat ≠ 0 ∧ Area x 4 := by
  have bounds := entry.space
  unfold StackRoom at bounds
  dsimp only
  rw [h.bp,h.sp,BitVec.add_assoc]
  change (bump (stackPtr s) 64).toNat = (stackPtr s).toNat + 64 ∧
    (bump (stackPtr s) 64).toNat ≠ 0 ∧ Area (bump (stackPtr s) 64) 4
  unfold Area
  rw [bump_nat (stackPtr s) 64 (by omega)]
  omega

theorem observed {w : ResultIO.Event} {v : Nat}
    (session : Session r k n i f a live) (entry : Entry s f a)
    (now : live es w.resume t) (p : Parent a s t 0x1d2f)
    (addr : w.buf r = (gpr t 5 + (-128#64)).toNat)
    (small : v < 2^32)
    (data : Kernel.Spec.Guarantees.ProcessView.BytesAt (r.state w.resume) 1 (w.buf r) (le32 v)) :
    memLoad t.external (gpr t 5 + (-128#64)) 32 = BitVec.ofNat 32 v := by
  rw [addr] at data
  have area : Area (gpr t 5 + (-128#64)) (le32 v).length := (p.statusPtr entry).2.2
  have raw : Resident t.external (gpr t 5 + (-128#64)) (le32 v) :=
    (ProcessTools.buffer_iff (session.here now).project (session.maps now) area).mpr data
  have len := resident32 (x := v.toUInt8) (y := (v/256).toUInt8)
    (z := (v/65536).toUInt8) (w := (v/16777216).toUInt8) (xs := []) raw
  apply BitVec.eq_of_toNat_eq
  rw [len,le32_exact small,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem visit {e : ResultIO.Event} (session : Session r k n i f a live)
    (now : live es j s) (hit : e ∈ es) : Capture.Visit r k n e := by
  obtain ⟨⟨lo,_,_,issued⟩,next,hi⟩ := (session.past now).calls.2.1 e hit
  exact ⟨lo,issued,next,Nat.le_trans hi (session.bound now)⟩

theorem lastCursor {v pid : Int}
    (h : Parent a s t 0x1d2f) (result : (gpr t 0).toInt = v)
    (child : (gpr t 14).toInt = pid) (done : v ≠ -11) :
    ∃ u, ToolsTrace.Cursor body1c35 t u (if v = pid then 0x1d3e else 0x2000) ∧
      gpr u = gpr t := by
  have site : Binary.Site body1c35 t 0x1d2f :=
    ⟨h.ready,h.ip,wide,h.buf.image.code body1c35Found⟩
  obtain ⟨u,path,regs⟩ := reapDecision site
  have no : gpr t 0 ≠ -11 := by
    intro eq
    rw [eq] at result
    exact done result.symm
  rw [ite_eq_right no] at path
  have matchesPid : gpr t 0 = gpr t 14 ↔ v = pid := by
    rw [← BitVec.toInt_inj,result,child]
  refine ⟨u,?_,regs⟩
  by_cases same : v = pid
  · rw [ite_eq_left same]
    rw [ite_eq_left (matchesPid.mpr same)] at path
    exact path
  · rw [ite_eq_right same]
    rw [ite_eq_right (mt matchesPid.mp same)] at path
    exact path

theorem lastWait {v pid : Int}
    (h : Parent a s t 0x1d2f) (result : (gpr t 0).toInt = v)
    (child : (gpr t 14).toInt = pid) (done : v ≠ -11) :
    ∃ u, Route t u ∧ Parent a s u (if v = pid then 0x1d3e else 0x2000) ∧
      u.external = t.external ∧ gpr u = gpr t := by
  obtain ⟨u,path,regs⟩ := lastCursor h result child done
  exact ⟨u,.ofLocal path.route,h.after path regs,path.mem,regs⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run
