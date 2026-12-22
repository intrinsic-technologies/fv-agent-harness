import Harness.Proofs.ProcessResultsDecimalGuard
import Harness.Proofs.ProcessResultsDecimalSign
import Harness.Proofs.ProcessResultsDecimalSignedBody
import Harness.Proofs.ProcessResultsDecimalMinusBody

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)

open _root_.JobChannel.Harness (literal)
variable {s t origin root : CPU} {xs : Bytes}

private theorem x1339 (h : ToolsTrace.Cursor signedCode origin s 0x1339) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1343 ∧ gpr t = setReg (gpr s) 1 (0x100000000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1343
    (mov_r64_imm64_effect_step 0x100001339 0x48 0xb9 (by decide) (by decide) 0x100000000)
    (mov_r64_imm64_effect_exact 0x100001339 0x48 0xb9 (by decide) (by decide) 0x100000000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)

private theorem x1343 (h : ToolsTrace.Cursor signedCode origin s 0x1343) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x1346 ∧ gpr t = gpr s ∧ cond t 8 = (gpr s 6).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1346
    (test_r64_r64_effect_step 0x100001343 0x48 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001343 0x48 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).SF = (gpr s 6 &&& gpr s 6).msb := e.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem x1346 (h : ToolsTrace.Cursor signedCode origin s 0x1346) :
    ∃ t, ToolsTrace.Cursor signedCode origin t (if cond s 8 then 0x13e9 else 0x134c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x13e9 else 0x134c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001346)
      (jcc_rel32_effect_step 0x100001346 8 0x9d) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001346)
      (jcc_rel32_effect_exact 0x100001346 8 0x9d) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x13e9 else pcAt 0x134c) = _
                          cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem x13e4 (h : ToolsTrace.Cursor signedCode origin s 0x13e4) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x14e5 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14e5
    (jmp_rel32_effect_step_data 0x1000013e4 0xfc (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x1000013e4 0xfc (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem signedBranch (liftStack : Lift) (room : ToolsShared.Room root)
    (h : Binary.Site signedCode s 0x1339) (old : Accum s xs)
    (arg : gpr s 7 = 0x10000c000) (bp : (gpr s 5).toNat + 16 = (stackPtr root).toNat) :
    ∃ t, Done root s t minusCode 0x14e5 (xs ++ literal (toString (gpr s 6).toInt)) signedWork := by
  obtain ⟨a,pa,ga⟩ := x1339 h.tracked
  obtain ⟨b,pb,gb,test⟩ := x1343 pa
  obtain ⟨v,pv,gv⟩ := x1346 pb
  have bit : cond b 8 = (gpr s 6).msb := by rw [test,ga]; rfl
  have init := safePath pv.route
  have buf : Accum v xs := old.same pv.mem
  have input : gpr v 6 = gpr s 6 := by rw [gv,gb,ga]; rfl
  have ptr : gpr v 7 = 0x10000c000 := by rw [gv,gb,ga]; exact arg
  have stack : (gpr v 5).toNat + 16 = (stackPtr root).toNat := by rw [gv,gb,ga]; exact bp
  have stride : gpr v 1 = 0x100000000 := by rw [gv,gb,ga]; rfl
  have keep : Keep s v work := by
    intro j hj
    have ne : j ≠ 1 := fun eq => hj (by rw [eq]; unfold work; decide)
    rw [gv,gb,ga,setReg,ite_eq_right ne]
  cases msb : (gpr s 6).msb with
  | false =>
    rw [bit,msb] at pv
    obtain ⟨w,r⟩ := signedBody liftStack room pv.toSite buf ptr stack stride
    obtain ⟨t,pt,gt⟩ := x13e4 r.site.tracked
    rw [nonnegative msb,← input]
    have out : Accum t (xs ++ ServiceElf.Http.decimal (gpr v 6).toNat) := r.buf.same pt.mem
    refine ⟨t,(init.join (safePath r.path)).join (safePath pt.route),
      ⟨pt.ready,pt.rip,wide,out.descriptor.image.code minusFound⟩,out,?_,?_⟩
    · rw [pt.mem,← pv.mem]
      exact r.writes
    · intro j hj
      have free : j ∉ work := fun hj' => hj (List.mem_cons_of_mem _ hj')
      rw [gt,r.keep j free,keep j free]
  | true =>
    rw [bit,msb] at pv
    have start : Binary.Site minusCode v 0x13e9 :=
      ⟨pv.ready,pv.rip,wide,buf.descriptor.image.code minusFound⟩
    obtain ⟨w,p,off_,value,k⟩ := sign start buf ptr
    obtain ⟨t,r⟩ := minusBody liftStack room p.site p.buf
      ((p.keep 7 (by unfold work; decide)).trans ptr)
      (by rw [p.keep 5 (by unfold work; decide)]; exact stack) (k.trans stride) off_
    rw [negative msb,← List.append_assoc,← input,← value]
    refine ⟨t,init.join (safePath (p.route.join r.path)),r.site,r.buf,?_,?_⟩
    · rw [← pv.mem]
      exact (p.frame.widen (Q := bodyWrites root) (fun _ hit => Or.inr hit)).trans r.writes
    · intro j hj
      have free : j ∉ work := fun hj' => hj (List.mem_cons_of_mem _ hj')
      rw [r.keep j hj,p.keep j free,keep j free]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
