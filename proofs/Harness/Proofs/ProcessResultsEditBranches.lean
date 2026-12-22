import Harness.Proofs.ProcessResultsEditTail
import Harness.Proofs.ProcessResultsEditLocalSpec
import Harness.Proofs.ProcessResultsStatFailureSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

open ToolsEffects (body19ce body1e7f body1e7fFound body2000 body2000Found)
variable {s t origin : CPU}

private theorem at19e6 (h : ToolsTrace.Cursor body19ce origin s 0x19e6) :
    ∃ t, ToolsTrace.Cursor body19ce origin t 0x19e9 ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x19e9
    (test_r64_r64_effect_step 0x1000019e6 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000019e6 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at19e9 (h : ToolsTrace.Cursor body19ce origin s 0x19e9) :
    ∃ t, ToolsTrace.Cursor body19ce origin t (if cond s 8 then 0x1f40 else 0x19ef) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1f40 else 0x19ef)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000019e9) (jcc_rel32_effect_step 0x1000019e9 8 0x551) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000019e9) (jcc_rel32_effect_exact 0x1000019e9 8 0x551) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1f40 else pcAt 0x19ef) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem renameBranch (h : Binary.Site body19ce s 0x19e6) :
    ∃ t, ToolsTrace.Cursor body19ce s t (if (gpr s 0).msb then 0x1f40 else 0x19ef) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at19e6 h.tracked
  obtain ⟨t,pt,et⟩ := at19e9 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at1f97 (h : ToolsTrace.Cursor body1e7f origin s 0x1f97) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1f9a ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f9a
    (test_r64_r64_effect_step 0x100001f97 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001f97 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at1f9a (h : ToolsTrace.Cursor body1e7f origin s 0x1f9a) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t (if cond s 8 then 0x2073 else 0x1fa0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x2073 else 0x1fa0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001f9a) (jcc_rel32_effect_step 0x100001f9a 8 0xd3) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001f9a) (jcc_rel32_effect_exact 0x100001f9a 8 0xd3) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x2073 else pcAt 0x1fa0) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem chmodBranch (h : Binary.Site body1e7f s 0x1f97) :
    ∃ t, ToolsTrace.Cursor body1e7f s t (if (gpr s 0).msb then 0x2073 else 0x1fa0) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1f97 h.tracked
  obtain ⟨t,pt,et⟩ := at1f9a pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem at1f40 (h : ToolsTrace.Cursor body1e7f origin s 0x1f40) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1f47 ∧ gpr t = setReg (gpr s) 7 0x100003089 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f47
    (lea_r64_effect_step 0x100001f40 0x48 (by decide) 7 (.rip 0x1142) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001f40 0x48 (by decide) 7 (.rip 0x1142) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1f47 (h : ToolsTrace.Cursor body1e7f origin s 0x1f47) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x207a ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x207a
    (jmp_rel32_effect_step_data 0x100001f47 0x12e (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100001f47 0x12e (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at2073 (h : ToolsTrace.Cursor body2000 origin s 0x2073) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x207a ∧ gpr t = setReg (gpr s) 7 0x100003000 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x207a
    (lea_r64_effect_step 0x100002073 0x48 (by decide) 7 (.rip 0xf86) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002073 0x48 (by decide) 7 (.rip 0xf86) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

inductive EditReply (s t : CPU) : Bool × Bytes → Prop where
  | done {u result} : Away t u → Output s u result → EditReply s t result
  | error {u : CPU} {name : String} {path : Bytes} {v : Word} :
      Away t u → SavedSlots s u → Binary.Site body2000 u 0x207a → PartialReply u [] →
      ToolsShared.Room u → 0x103ef0120 ≤ (stackPtr u).toNat →
      Message (gpr u 7) (literal name) → gpr u 0 = v →
      Resident u.external 0x10002c0d0 (path ++ [0]) → 0 ∉ path → path.length ≤ 299 →
      EditReply s t (false,ResultIO.failure name path v.toInt)

theorem EditReply.before {u : CPU} {result : Bool × Bytes} (h : EditReply u u result)
    (slots : SavedSlots s u) (path : Away t u) : EditReply s t result := by
  cases h with
  | done steps out => exact .done (path.join steps) (prepend slots out)
  | error steps keep p buf room low name code data clean len =>
    exact .error (path.join steps) (chain slots keep) p buf room low name code data clean len

theorem EditReply.finish {result : Bool × Bytes} (h : EditReply s t result)
    (failure : Stat.FailureAt207a) : ∃ u, Route t u ∧ Output s u result := by
  cases h with
  | done path out => exact ⟨_,forget path,out⟩
  | error path slots p buf room low name code data clean len =>
    obtain ⟨v,route,out⟩ := failure p buf room low name code data clean len
    exact ⟨v,(forget path).join route,prepend slots out⟩

theorem chmodFailure (site : Binary.Site body1e7f s 0x2073)
    (buf : PartialReply s []) (room : ToolsShared.Room s)
    (low : 0x103ef0120 ≤ (stackPtr s).toNat)
    {path : Bytes} (data : Resident s.external 0x10002c0d0 (path ++ [0]))
    (clean : 0 ∉ path) (len : path.length ≤ 255) :
    EditReply s s (false, ResultIO.failure "chmod" path (gpr s 0).toInt) := by
  have p : Binary.Site body2000 s 0x2073 :=
    ⟨site.ready,site.rip,wide,buf.image.code body2000Found⟩
  obtain ⟨a,pa,ea⟩ := at2073 p.tracked
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ea]; rfl
  exact .error (name := "chmod") (v := gpr s 0) (path := path)
    (away pa.route (by decide)) (stable pa.mem sp) pa.toSite
    (buf.same pa.mem) (by rw [ToolsShared.Room,sp]; exact room) (by rw [sp]; exact low)
    (by rw [ea]; exact .namechmod) (by rw [ea]; rfl)
    (by rw [pa.mem]; exact data) clean (by omega)

theorem renameFailure (site : Binary.Site body19ce s 0x1f40)
    (buf : PartialReply s []) (room : ToolsShared.Room s)
    (low : 0x103ef0120 ≤ (stackPtr s).toNat)
    {path : Bytes} (data : Resident s.external 0x10002c0d0 (path ++ [0]))
    (clean : 0 ∉ path) (len : path.length ≤ 255) :
    EditReply s s (false, ResultIO.failure "rename" path (gpr s 0).toInt) := by
  have p : Binary.Site body1e7f s 0x1f40 :=
    ⟨site.ready,site.rip,wide,buf.image.code body1e7fFound⟩
  obtain ⟨a,pa,ea⟩ := at1f40 p.tracked
  obtain ⟨b,pb,eb⟩ := at1f47 pa
  have sp : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [eb,ea]; rfl
  have reply := buf.same pb.mem
  exact .error (name := "rename") (v := gpr s 0) (path := path)
    (away pb.route (by decide)) (stable pb.mem sp)
    ⟨pb.ready,pb.rip,wide,reply.image.code body2000Found⟩ reply
    (by rw [ToolsShared.Room,sp]; exact room) (by rw [sp]; exact low)
    (by rw [eb,ea]; exact .namerename) (by rw [eb,ea]; rfl)
    (by rw [pb.mem]; exact data) clean (by omega)

end JobChannel.HTTPS.Agent.ProcessResults.Edit
