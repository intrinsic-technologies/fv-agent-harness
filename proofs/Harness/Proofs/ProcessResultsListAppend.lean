import Harness.Proofs.ProcessResultsListRow
import Harness.Proofs.ProcessResultsListHelpers

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body19ce body19ceFound)
open Controller (word)
open Harness.Spec.Headline

variable {check : Prop} {s p t : CPU} {pc ret off : Nat} {xs ys : Bytes} {e : ResultIO.Entry}

theorem libSite (out : LibraryReturn s p pc xs) : Binary.Site body19ce p pc :=
  ⟨out.ready,out.rip,wide,out.buf.descriptor.image.code body19ceFound⟩

theorem libRoom (out : LibraryReturn s p pc xs) (room : ToolsShared.Room s) :
    ToolsShared.Room p := by
  have sp : stackPtr p = stackPtr s := out.keep 4 (by decide)
  rw [ToolsShared.Room,sp]; exact room

theorem libJoin (first : LibraryReturn s p pc xs) (last : LibraryReturn p t ret ys) :
    LibraryReturn s t ret ys := by
  refine ⟨first.route.join last.route,last.ready,last.rip,last.buf,first.frame.trans ?_,
    fun j ne => (last.keep j ne).trans (first.keep j ne)⟩
  have sp : stackPtr p = stackPtr s := first.keep 4 (by decide)
  have frame := last.frame
  unfold libraryWrites Spills at frame ⊢
  rw [sp] at frame
  exact frame

theorem libStep (path : ToolsTrace.Cursor body19ce s t pc) (buf : Accum s xs)
    (regs : gpr t = gpr s) : LibraryReturn s t pc xs :=
  ⟨.ofLocal path.route,path.ready,path.rip,buf.same path.mem,
    by rw [path.mem]; exact .refl,fun j _ => congrFun regs j⟩

private theorem libArgs (path : ToolsTrace.Cursor body19ce s p pc) (buf : Accum s xs)
    (kept : ∀ j, j ≠ 6 → j ≠ 7 → gpr p j = gpr s j) : LibraryReturn s p pc xs := by
  refine ⟨.ofLocal path.route,path.ready,path.rip,buf.same path.mem,
    by rw [path.mem]; exact .refl,?_⟩
  intro j ne
  exact kept j (by intro eq; subst j; exact ne (by decide)) (by intro eq; subst j; exact ne (by decide))

private theorem writable (buf : Accum s xs) (room : ToolsShared.Room s) :
    DataWritable s (pushAddr s) 8 := by
  have sp := room.push
  unfold ToolsShared.Room at room
  exact buf.descriptor.image.write (.inr (by omega))

theorem effective (idx : gpr s 3 = word off) (src : gpr s 15 = 0x100040350) :
    gpr s 3 + (gpr s 15 <<< 0) = rowAddr off := by
  rw [idx,src,BitVec.shiftLeft_zero,BitVec.add_comm]
  rfl

private theorem nameArgs (site : Binary.Site body19ce s 0x1abb)
    (idx : gpr s 3 = word off) (base : gpr s 13 = 0x10000c000)
    (src : gpr s 15 = 0x100040350) :
    ∃ p, ToolsTrace.Cursor body19ce s p 0x1ac6 ∧
      gpr p = setReg (setReg (gpr s) 6 (rowAddr off + 11)) 7 0x10000c000 := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1abf
    (lea_r64_effect_step 0x100001abb 0x4a (by decide) 6 (.sib 3 (some 15) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001abb 0x4a (by decide) 6 (.sib 3 (some 15) 0 .none) (by decide) (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have ra : gpr a = setReg (gpr s) 6 (gpr s 3 + (gpr s 15 <<< 0) + 0) :=
    written (s := s) (t := a) (d := 6) ea.writes (fun j ne =>
      ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  obtain ⟨b,pb,eb⟩ := ToolsTrace.exec pa 0x1ac3
    (add_r64_imm8_effect_step 0x100001abf 0x48 0xc6 0xb (by decide) (by decide) (by decide))
    (add_r64_imm8_effect_exact 0x100001abf 0x48 0xc6 0xb (by decide) (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have rb : gpr b = setReg (gpr a) 6 (gpr a 6 + 11) :=
    written (s := a) (t := b) (d := 6) eb.writes (fun j ne =>
      eb.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
  obtain ⟨p,pp,ep⟩ := ToolsTrace.exec pb 0x1ac6
    (mov_r64_r64_effect_step 0x100001ac3 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ac3 0x4c 0xef (by decide) (by decide))
    pb.rip rfl rfl rfl rfl
  have rp : gpr p = setReg (gpr b) 7 (gpr b 13) :=
    written (s := b) (t := p) (d := 7) ep.writes (fun j ne =>
      ep.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
  have old : gpr b 13 = 0x10000c000 := by rw [rb,ra]; exact base
  rw [effective idx src,Controller.plus_zero] at ra
  refine ⟨p,pp,?_⟩
  rw [rp,old,rb,ra]
  funext j
  by_cases eq : j = 6
  · subst j; rfl
  · simp only [setReg,ite_eq_right eq]

theorem appendName (append : StringCall check) (site : Binary.Site body19ce s 0x1abb)
    (room : ToolsShared.Room s) (buf : Accum s xs) (row : Row s.external off e)
    (bound : off+72 ≤ 4096) (idx : gpr s 3 = word off) (base : gpr s 13 = 0x10000c000)
    (src : gpr s 15 = 0x100040350) :
    ∃ t, PathIf check s t ∧ LibraryReturn s t 0x1acb (xs ++ e.name) := by
  obtain ⟨p,pp,regs⟩ := nameArgs site idx base src
  have start := libArgs pp buf (by
    intro j n6 n7
    simp only [regs,setReg,ite_eq_right n6,ite_eq_right n7])
  have pr := libRoom start room
  have addr := rowNat (off := off) (by omega)
  have name : (rowAddr off + 11).toNat = 0x100040350 + off + 11 := by
    have eleven : (11 : Word).toNat = 11 := rfl
    rw [BitVec.toNat_add_of_lt] <;> omega
  have size := row.short
  have data : Resident p.external (rowAddr off + 11) (e.name ++ [0]) := by
    rw [pp.mem]; exact row.name
  have str : ToolsArgs.CStringAt p (rowAddr off + 11) e.name :=
    ⟨start.buf.descriptor.image.bytes data (.inl (by
      rw [List.length_append,List.length_singleton]; omega)),row.clean⟩
  obtain ⟨a,call⟩ := ToolsTrace.direct pp.toSite (writable start.buf pr) 0x1190 0x1acb
    0xfffff6c5 rfl rfl rfl rfl (by decide)
  obtain ⟨t,out,safe⟩ := append (src := rowAddr off + 11) (bs := e.name)
    start.buf pr (by omega) (.inl (by omega)) str
    (by rw [regs]; rfl) (by rw [regs]; rfl) call (by decide)
  exact ⟨t,fun h => safeCall pp call (safe h),libJoin start out⟩

private theorem appendChar (append : CharCall check) (ch : UInt8)
    (room : ToolsShared.Room s) (buf : Accum s xs)
    (path : ToolsTrace.Cursor body19ce s p pc)
    (regs : gpr p = setReg (setReg (gpr s) 7 0x10000c000) 6 (word ch.toNat))
    (small : (pcAt ret).toNat < memoryLimit Mem)
    (push : DataWritable p (pushAddr p) 8 → ∃ a, ToolsTrace.Pushed p a 0x1210 (pcAt ret))
    (clear : pcAt pc ≠ ToolIO.toolArgsReturnPC ∧ pcAt pc ≠ ToolIO.dispatchPC := by decide) :
    ∃ t, PathIf check s t ∧ LibraryReturn s t ret (xs ++ [ch]) := by
  have start := libArgs path buf (by
    intro j n6 n7
    simp only [regs,setReg,ite_eq_right n6,ite_eq_right n7])
  have pr := libRoom start room
  obtain ⟨a,call⟩ := push (writable start.buf pr)
  have arg : octet p 6 = ch.toBitVec := by
    rw [octet,regs]
    change (word ch.toNat).setWidth 8 = _
    exact (show ∀ v : UInt8, (word v.toNat).setWidth 8 = v.toBitVec by decide) ch
  obtain ⟨t,out,safe⟩ := append (b := ch) start.buf pr (by rw [regs]; rfl) arg call small
  exact ⟨t,fun h => safeCall path call (safe h) (by decide) clear,libJoin start out⟩

theorem newline (append : CharCall check) (site : Binary.Site body19ce s 0x1aa0)
    (room : ToolsShared.Room s) (buf : Accum s xs) (base : gpr s 13 = 0x10000c000) :
    ∃ t, PathIf check s t ∧ LibraryReturn s t 0x1aad (xs ++ [10]) := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1aa3
    (mov_r64_r64_effect_step 0x100001aa0 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001aa0 0x4c 0xef (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have ra : gpr a = setReg (gpr s) 7 (gpr s 13) :=
    written (s := s) (t := a) (d := 7) ea.writes (fun j ne =>
      ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
  obtain ⟨p,pp,ep⟩ := ToolsTrace.exec pa 0x1aa8
    (mov_r32_imm32_effect_step 0x100001aa3 0xbe (by decide) 0xa)
    (mov_r32_imm32_effect_exact 0x100001aa3 0xbe (by decide) 0xa)
    pa.rip rfl rfl rfl rfl
  have rp : gpr p = setReg (gpr a) 6 10 := written (s := a) (t := p) (d := 6) ep.writes
    (fun j ne => ep.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  exact appendChar append 10 room buf pp (by rw [rp,ra,base]; rfl) (by decide)
    (fun w => ToolsTrace.direct pp.toSite w 0x1210 0x1aad 0xfffff763 rfl rfl rfl rfl (by decide))

private theorem slash (append : CharCall check) (site : Binary.Site body19ce s 0x1ad3)
    (room : ToolsShared.Room s) (buf : Accum s xs) (base : gpr s 13 = 0x10000c000) :
    ∃ t, PathIf check s t ∧ LibraryReturn s t 0x1aa0 (xs ++ [47]) := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1ad6
    (mov_r64_r64_effect_step 0x100001ad3 0x4c 0xef (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ad3 0x4c 0xef (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have ra : gpr a = setReg (gpr s) 7 (gpr s 13) :=
    written (s := s) (t := a) (d := 7) ea.writes (fun j ne =>
      ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
  obtain ⟨p,pp,ep⟩ := ToolsTrace.exec pa 0x1adb
    (mov_r32_imm32_effect_step 0x100001ad6 0xbe (by decide) 0x2f)
    (mov_r32_imm32_effect_exact 0x100001ad6 0xbe (by decide) 0x2f)
    pa.rip rfl rfl rfl rfl
  have rp : gpr p = setReg (gpr a) 6 47 := written (s := a) (t := p) (d := 6) ep.writes
    (fun j ne => ep.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  obtain ⟨b,safe,out⟩ := appendChar (ret := 0x1ae0) append 47 room buf pp (by rw [rp,ra,base]; rfl)
    (by decide) (fun w => ToolsTrace.direct pp.toSite w 0x1210 0x1ae0 0xfffff730 rfl rfl rfl rfl (by decide))
  have last := libSite out
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec last.tracked 0x1aa0
    (jmp_rel8_effect_step_data 0x100001ae0 0xbe (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001ae0 0xbe (Nat.lt_of_lt_of_le (by decide) wide))
    last.rip rfl rfl rfl rfl
  have rt : gpr t = gpr b := funext fun j =>
    et.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  exact ⟨t,safe.after (safeLocal pt.route),libJoin out (libStep pt out.buf rt)⟩

private theorem checkKind (site : Binary.Site body19ce s 0x1acb)
    (image : Loaded s.external) (row : Row s.external off e) (bound : off+72 ≤ 4096)
    (idx : gpr s 3 = word off) (src : gpr s 15 = 0x100040350) :
    ∃ t, ToolsTrace.Cursor body19ce s t (if e.directory then 0x1ad3 else 0x1aa0) ∧
      gpr t = gpr s := by
  have addr := rowNat (off := off) (by omega)
  have read : DataReadable s (gpr s 3 + (gpr s 15 <<< 0) + 10) 1 := by
    rw [effective idx src]
    have ten : (10 : Word).toNat = 10 := rfl
    exact image.read (.inl (by rw [BitVec.toNat_add_of_lt] <;> omega))
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1ad1
    (cmp_m8_imm8_rex_effect_step_data 0x100001acb 0x42 (by decide) (.sib 3 (some 15) 0 (.d8 0xa))
      (by decide) (by decide) (by decide) 0x4)
    (cmp_m8_imm8_rex_effect_exact_data 0x100001acb 0x42 (by decide) (.sib 3 (some 15) 0 (.d8 0xa))
      (by decide) (by decide) (by decide) 0x4)
    ⟨site.rip,read⟩ rfl rfl rfl rfl
  have ra : gpr a = gpr s := funext fun j =>
    ea.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have flags : CoreTransfer.status a =
      cmpSpec (memLoad s.external (gpr s 3 + (gpr s 15 <<< 0) + 10) 8) 4 := sameFlags ea.flags
  have test : cond a 5 = !e.directory := by
    rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF,effective idx src,row.kind]
    cases e.directory <;> rfl
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec pa (if cond a 5 then 0x1aa0 else 0x1ad3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ad1)
      (jcc_rel8_effect_step 0x100001ad1 5 0xcd) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ad1)
      (jcc_rel8_effect_exact 0x100001ad1 5 0xcd) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x1aa0 else pcAt 0x1ad3) = _
      cases cond a 5 <;> rfl)
  have rt : gpr t = gpr a := funext fun j =>
    et.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  rw [test] at pt
  refine ⟨t,?_,rt.trans ra⟩
  cases dir : e.directory <;> rw [dir] at pt <;> exact pt

theorem appendRow (append : StringCall check) (put : CharCall check)
    (site : Binary.Site body19ce s 0x1abb) (room : ToolsShared.Room s) (buf : Accum s xs)
    (row : Row s.external off e) (bound : off+72 ≤ 4096) (idx : gpr s 3 = word off)
    (base : gpr s 13 = 0x10000c000) (src : gpr s 15 = 0x100040350) :
    ∃ t, PathIf check s t ∧ LibraryReturn s t 0x1aad (xs ++ ResultIO.listEntry e) := by
  obtain ⟨a,namePath,name⟩ := appendName append site room buf row bound idx base src
  have data := row.move (t := a) bound room name.frame
  obtain ⟨b,pb,rb⟩ := checkKind (libSite name) name.buf.descriptor.image data bound
    ((name.keep 3 (by decide)).trans idx) ((name.keep 15 (by decide)).trans src)
  have start := libJoin name (libStep pb name.buf rb)
  have safe := namePath.after (safeLocal pb.route)
  have ptr : gpr b 13 = 0x10000c000 := (start.keep 13 (by decide)).trans base
  unfold ResultIO.listEntry
  by_cases yes : e.directory = true
  · rw [ite_eq_left yes] at start ⊢
    obtain ⟨c,slashPath,out⟩ := slash put (libSite start) (libRoom start room) start.buf ptr
    obtain ⟨t,linePath,endLine⟩ := newline put (libSite out) (libRoom out (libRoom start room)) out.buf
      ((out.keep 13 (by decide)).trans ptr)
    have done := libJoin start (libJoin out endLine)
    rw [List.append_assoc,List.append_assoc,List.singleton_append] at done
    exact ⟨t,safe.join (slashPath.join linePath),done⟩
  · rw [ite_eq_right yes] at start ⊢
    obtain ⟨t,linePath,endLine⟩ := newline put (libSite start) (libRoom start room) start.buf ptr
    have done := libJoin start endLine
    rw [List.append_assoc] at done
    exact ⟨t,safe.join linePath,done⟩

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
