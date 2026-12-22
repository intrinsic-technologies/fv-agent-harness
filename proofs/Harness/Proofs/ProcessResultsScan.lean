import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessToolsTrace
import X86Proofs.Instructions.Not.Generated.R.Triple

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (strCode strFound)
open ToolsArgs (CStringAt)
open Controller.UTF8 (sameBytes)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

variable {src dst : Word} {n : Nat}

private theorem startString (h : Binary.Site strCode s 0x1190) :
    ∃ t, ToolsTrace.Cursor strCode s t 0x11a0 ∧ gpr t = setReg (gpr s) 1 (-1) := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec h.tracked 0x1197
    (mov_r64_imm32_effect_step 0x100001190 0x48 0xc1 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x100001190 0x48 0xc1 (by decide) (by decide) (by decide) 0xffffffff)
    h.rip rfl rfl rfl rfl
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec pa 0x11a0
    (nop_m_effect_step 0x100001197 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001197 [0x66] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have reg : gpr t = gpr a := funext fun j => et.agrees.agree (.reg j)
    (by change _ ∉ [Component.rip]; simp) rfl
  refine ⟨t,pt,reg.trans ?_⟩
  exact written (t := a) (s := s) (d := 1) ea.writes (fun j ne => ea.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)

private theorem pc11a0 (h : ToolsTrace.Cursor strCode origin s 0x11a0) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 1) 1) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11a5 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 1) 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11a5
    (cmp_m8_imm8_effect_step_data 0x1000011a0 (.sib 6 (some 1) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000011a0 (.sib 6 (some 1) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 1) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem pc11a5 (h : ToolsTrace.Cursor strCode origin s 0x11a5) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11a9 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11a9
    (lea_r64_effect_step 0x1000011a5 0x48 (by decide) 1 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000011a5 0x48 (by decide) 1 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 1) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem pc11a9 (h : ToolsTrace.Cursor strCode origin s 0x11a9) :
    ∃ t, ToolsTrace.Cursor strCode origin t (if cond s 5 then 0x11a0 else 0x11ab) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x11a0 else 0x11ab)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000011a9) (jcc_rel8_effect_step 0x1000011a9 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000011a9) (jcc_rel8_effect_exact 0x1000011a9 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x11a0 else pcAt 0x11ab) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem strByte {a : Word} (h : CStringAt s a xs) : DataReadable s (a+0) 1 ∧
    memLoad s.external (a+0) 8 = (xs.headD 0).toBitVec := by
  refine ⟨h.src.read 0 (by simp),?_⟩
  have v := resident8 h.src.data 0 (by simp)
  cases xs <;> exact v

private theorem byteEq : ∀ b : UInt8, (b.toBitVec == 0) = decide (b = 0) := by decide

private theorem scanLoop {k : Nat} (p : Binary.Site strCode s 0x11a0)
    (str : CStringAt s (bump (gpr s 6) k) xs) (idx : gpr s 1 + 1 = word k) :
    ∃ t, ToolsTrace.Cursor strCode s t 0x11ab ∧
      Keep s t [1] ∧ gpr t 1 = word (k + xs.length) := by
  induction xs generalizing k s
  all_goals
    have addr : gpr s 6 + (gpr s 1 <<< 0) + 1 = bump (gpr s 6) k + 0 := by
      rw [BitVec.shiftLeft_zero,BitVec.add_assoc,idx,bump]; exact (BitVec.add_zero _).symm
    obtain ⟨a,pa,ga,fa⟩ := pc11a0 p.tracked (by rw [addr]; exact (strByte str).1)
    obtain ⟨b,pb,gb,fb⟩ := pc11a5 pa
    obtain ⟨c,pc,gc⟩ := pc11a9 pb
    have kc : Keep s c [1] := by
      intro j hj; rw [gc,gb,ga,setReg,ite_eq_right (by simpa only [List.mem_singleton] using hj)]
    have count : gpr c 1 = word k := by rw [gc,gb,ga,idx]; rfl
    rw [fb,fa,addr,(strByte str).2,byteEq] at pc
  · exact ⟨c,pc,kc,count⟩
  · rename_i x ys ih
    have nz : x ≠ 0 := fun e => str.clean (List.mem_cons.mpr (.inl e.symm))
    rw [List.headD_cons,decide_eq_false nz] at pc
    have next : CStringAt c (bump (gpr c 6) (k+1)) ys := by
      rw [kc 6 (by decide),bump_add]
      exact ⟨sameBytes (str.src.cut (d := [x]) (raw := ys ++ [0])) pc.mem,
        fun hit => str.clean (List.mem_cons_of_mem _ hit)⟩
    obtain ⟨u,qu,ku,v⟩ := ih pc.toSite next (by rw [count]; exact Controller.successor _)
    rw [List.length_cons,show k + (ys.length + 1) = k+1+ys.length by omega]
    exact ⟨u,pc.join qu,fun j hj => (ku j hj).trans (kc j hj),v⟩

theorem scanString (p : Binary.Site strCode s 0x1190) (str : CStringAt s (gpr s 6) xs) :
    ∃ t, ToolsTrace.Cursor strCode s t 0x11ab ∧ Keep s t [1] ∧ gpr t 1 = word xs.length := by
  obtain ⟨a,pa,ea⟩ := startString p
  have input : CStringAt a (bump (gpr a 6) 0) xs := by
    rw [bump_zero,ea]
    exact ⟨sameBytes str.src pa.mem,str.clean⟩
  obtain ⟨t,pt,k,n⟩ := scanLoop pa.toSite input (by rw [ea]; change -1#64 + 1 = 0#64; decide)
  refine ⟨t,pa.join pt,?_,by rw [Nat.zero_add] at n; exact n⟩
  intro j ne
  rw [k j ne,ea,setReg,ite_eq_right (by simpa only [List.mem_singleton] using ne)]

end JobChannel.HTTPS.Agent.ProcessResults
