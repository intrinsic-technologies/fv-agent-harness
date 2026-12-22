import Harness.Proofs.ProcessResultsListHelpers
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body19ce body19ceFound body2000Found)
open Controller (word natWord)
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

variable {check : Prop} {s t u : CPU} {xs : Bytes} {ok : Bool}

theorem slotsSame (sp : stackPtr t = stackPtr s) (mem : t.external = s.external) :
    SavedSlots s t := SavedSlots.same sp mem

theorem slotsJoin (p : SavedSlots s t) (q : SavedSlots t u) : SavedSlots s u :=
  p.trans q

theorem flagArea (space : StackRoom s) (bp : gpr s 5 = stackPtr s + 0xc0) :
    ToolsShared.Area (gpr s 5 + 0xffffffffffffffc8) 8 := by
  unfold StackRoom at space
  right
  rw [bp,BitVec.add_assoc,show (0xc0 : Word) + 0xffffffffffffffc8 = 0x88 from rfl]
  have n : (0x88 : Word).toNat = 136 := rfl
  rw [BitVec.toNat_add_of_lt] <;> omega

private theorem branch (site : Binary.Site body19ce s 0x1b19)
    (read : DataReadable s (gpr s 5 + 0xffffffffffffffc8) 8)
    (val : memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64 = (if ok then 1 else 0)) :
    ∃ t, ToolsTrace.Cursor body19ce s t (if ok then 0x1b26 else 0x2085) ∧
      gpr t = setReg (gpr s) 15 (if ok then 1 else 0) := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1b1d
    (mov_r64_m64_effect_step_data 0x100001b19 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001b19 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨site.rip,read⟩ rfl rfl rfl rfl
  have ra : gpr a = setReg (gpr s) 15 (memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64) :=
    written (s := s) (t := a) (d := 15) ea.writes (fun j ne =>
      ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
  obtain ⟨b,pb,eb⟩ := ToolsTrace.exec pa 0x1b20
    (test_r32_r32_rex_effect_step 0x100001b1d 0x45 0xff (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x100001b1d 0x45 0xff (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have rb : gpr b = gpr a := funext fun j =>
    eb.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have zero : (CoreTransfer.status b).ZF = ((dword a 15 &&& dword a 15) == 0) :=
    eb.flags.2.2.2.1
  have test : cond b 4 = !ok := by
    rw [CoreTransfer.cond,condHolds_4,zero,BitVec.and_self,dword,ra,val]
    cases ok <;> rfl
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec pb (if cond b 4 then 0x2085 else 0x1b26)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b20)
      (jcc_rel32_effect_step 0x100001b20 4 0x55f) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001b20)
      (jcc_rel32_effect_exact 0x100001b20 4 0x55f) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    pb.rip rfl rfl rfl (by
      change (if cond b 4 then pcAt 0x2085 else pcAt 0x1b26) = _
      cases cond b 4 <;> rfl)
  have rt : gpr t = gpr b := funext fun j =>
    et.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  rw [test] at pt
  exact ⟨t,by cases ok <;> exact pt,by rw [rt,rb,ra,val]⟩

private theorem count (site : Binary.Site body19ce s 0x1b26) (h : Accum s xs) :
    ∃ t, ToolsTrace.Cursor body19ce s t (if xs.isEmpty then 0x1b34 else 0x2085) ∧
      gpr t = gpr s := by
  have read : DataReadable s 0x10000c008 8 := h.descriptor.image.read (.inl (by decide))
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1b2e
    (cmp_m64_imm8_effect_step_data 0x100001b26 0x48 (by decide) (.rip 0xa4da) (by decide) (by decide) (by decide) 0x0)
    (cmp_m64_imm8_effect_exact_data 0x100001b26 0x48 (by decide) (.rip 0xa4da) (by decide) (by decide) (by decide) 0x0)
    ⟨site.rip,read⟩ rfl rfl rfl rfl
  have ra : gpr a = gpr s := funext fun j =>
    ea.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have flags : CoreTransfer.status a = cmpSpec (memLoad s.external 0x10000c008 64) 0 :=
    sameFlags ea.flags
  have test : cond a 5 = !xs.isEmpty := by
    rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF]
    cases h with
    | fit buf =>
      have bound := buf.bound
      rw [buf.count]
      have len := natWord (i := xs.length) (by omega)
      cases xs with
      | nil => rfl
      | cons x tail =>
        have ne : word (x :: tail).length ≠ 0 := by
          intro eq
          rw [eq] at len
          simp at len
        rw [beq_eq_false_iff_ne.mpr ne]
        rfl
    | full _ full _ over =>
      rw [full]
      cases xs with
      | nil => exact False.elim (Nat.not_lt_zero _ over)
      | cons => rfl
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec pa (if cond a 5 then 0x2085 else 0x1b34)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b2e)
      (jcc_rel32_effect_step 0x100001b2e 5 0x551) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001b2e)
      (jcc_rel32_effect_exact 0x100001b2e 5 0x551) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    pa.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x2085 else pcAt 0x1b34) = _
      cases cond a 5 <;> rfl)
  have rt : gpr t = gpr a := funext fun j =>
    et.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  rw [test] at pt
  refine ⟨t,?_,rt.trans ra⟩
  cases emp : xs.isEmpty <;> rw [emp] at pt <;> exact pt

private theorem emptyArgs (site : Binary.Site body19ce s 0x1b34) :
    ∃ p, ToolsTrace.Cursor body19ce s p 0x1b42 ∧
      gpr p = setReg (setReg (gpr s) 7 0x10000c000) 6 0x10000300d := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1b3b
    (lea_r64_effect_step 0x100001b34 0x48 (by decide) 7 (.rip 0xa4c5) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b34 0x48 (by decide) 7 (.rip 0xa4c5) (by decide) (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have ra : gpr a = setReg (gpr s) 7 0x10000c000 := written (t := a) (s := s) (d := 7)
    ea.writes (fun j ne => ea.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
  obtain ⟨p,pp,ep⟩ := ToolsTrace.exec pa 0x1b42
    (lea_r64_effect_step 0x100001b3b 0x48 (by decide) 6 (.rip 0x14cb) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b3b 0x48 (by decide) 6 (.rip 0x14cb) (by decide) (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have rp : gpr p = setReg (gpr a) 6 0x10000300d := written (t := p) (s := a) (d := 6)
    ep.writes (fun j ne => ep.agrees.agree (.reg j)
      (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  exact ⟨p,pp,by rw [rp,ra]⟩

theorem slotsLibrary (space : StackRoom s) (sp : stackPtr t = stackPtr s)
    (frame : Changed s.external t.external (libraryWrites s)) : SavedSlots s t := by
  refine SavedSlots.ofChange space sp frame ?_
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have count : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  unfold StackRoom at space
  unfold libraryWrites Spills SpanAt
  intros
  omega

private theorem earlierWrites (mem : t.external = s.external) (sp : stackPtr t = stackPtr s)
    (frame : Changed t.external u.external (libraryWrites t)) :
    Changed s.external u.external (libraryWrites s) := by
  unfold libraryWrites Spills at frame ⊢
  rw [mem,sp] at frame
  exact frame

private theorem empty (append : StringCall check) (site : Binary.Site body19ce s 0x1b34)
    (room : ToolsShared.Room s) (space : StackRoom s) (buf : Accum s [])
    (ok : gpr s 15 = 1) :
    ∃ t, PathIf check s t ∧ Route s t ∧ Changed s.external t.external (libraryWrites s) ∧
      Output s t (true,literal "(empty directory)") := by
  obtain ⟨p,pp,regs⟩ := emptyArgs site
  have sp : stackPtr p = stackPtr s := by change gpr p 4 = _; rw [regs]; rfl
  have pr : ToolsShared.Room p := by rw [ToolsShared.Room,sp]; exact room
  have before := buf.same pp.mem
  have writable : DataWritable p (pushAddr p) 8 := before.descriptor.image.write (.inr (by
    have := pr.push
    unfold ToolsShared.Room at pr
    omega))
  obtain ⟨a,call⟩ := ToolsTrace.direct pp.toSite writable 0x1190 0x1b47 0xfffff649
    rfl rfl rfl rfl (by decide)
  obtain ⟨b,out,safe⟩ := append (src := 0x10000300d) (bs := literal "(empty directory)")
    before pr (by decide) (by decide)
    (Message.emptyDir.source before.descriptor.image) (by rw [regs]; rfl) (by rw [regs]; rfl)
    call (by decide)
  have last : Binary.Site body19ce b 0x1b47 :=
    ⟨out.ready,out.rip,wide,out.buf.descriptor.image.code body19ceFound⟩
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec last.tracked 0x2085
    (jmp_rel32_effect_step_data 0x100001b47 0x539 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100001b47 0x539 (Nat.lt_of_lt_of_le (by decide) wide))
    last.rip rfl rfl rfl rfl
  have rt : gpr t = gpr b := funext fun j =>
    et.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have after := out.buf.same pt.mem
  have st : stackPtr t = stackPtr p := by change gpr t 4 = _; rw [rt]; exact out.keep 4 (by decide)
  have frame : Changed p.external t.external (libraryWrites p) := by rw [pt.mem]; exact out.frame
  have writes := earlierWrites (s := s) (t := p) (u := t) pp.mem sp frame
  refine ⟨t,fun h => (safeCall pp call (safe h)).join (safeLocal pt.route),
    ((Route.ofLocal pp.route).join out.route).append pt.route,writes,
    slotsLibrary space (st.trans sp) writes,
    ⟨pt.ready,pt.rip,wide,after.descriptor.image.code body2000Found⟩,after.assembled (by decide),?_⟩
  have yes : gpr t 15 = 1 := by rw [rt,out.keep 15 (by decide),regs]; exact ok
  rw [dword,yes]; rfl

private theorem onClosed (append : StringCall check) (site : Binary.Site body19ce s 0x1b19)
    (room : ToolsShared.Room s) (space : StackRoom s) (bp : gpr s 5 = stackPtr s + 0xc0)
    (val : memLoad s.external (gpr s 5 + 0xffffffffffffffc8) 64 = (if ok then 1 else 0))
    (buf : if ok then Accum s xs else Assembled s xs) :
    ∃ t, PathIf check s t ∧ Route s t ∧ Changed s.external t.external (libraryWrites s) ∧
      Output s t (ok, if ok && xs.isEmpty then literal "(empty directory)" else xs) := by
  have image : Loaded s.external := by
    cases ok
    · exact (show Assembled s xs from buf).descriptor.image
    · exact (show Accum s xs from buf).descriptor.image
  obtain ⟨a,pa,ra⟩ := branch (ok := ok) site (image.read (flagArea space bp)) val
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ra]; rfl
  have sa := slotsSame sp pa.mem
  cases ok with
  | false =>
    have out := (show Assembled s xs from buf).same pa.mem
    exact ⟨a,fun _ => safeLocal pa.route,.ofLocal pa.route,by rw [pa.mem]; exact .refl,
      sa,⟨pa.ready,pa.rip,wide,out.descriptor.image.code body2000Found⟩,out,by rw [dword,ra]; rfl⟩
  | true =>
    have before := (show Accum s xs from buf).same pa.mem
    obtain ⟨b,pb,rb⟩ := count pa.toSite before
    have sb : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [rb]; exact sp
    have path := pa.join pb
    have slots := slotsSame sb path.mem
    have yes : gpr b 15 = 1 := by rw [rb,ra]; rfl
    cases xs with
    | nil =>
      obtain ⟨t,safe,route,frame,out⟩ := empty append pb.toSite (by rw [ToolsShared.Room,sb]; exact room)
        (by rw [StackRoom,sb]; exact space) (before.same pb.mem) yes
      exact ⟨t,fun h => (safeLocal path.route).join (safe h),(Route.ofLocal path.route).join route,
        earlierWrites (s := s) (t := b) (u := t) path.mem sb frame,slotsJoin slots out.toSavedSlots,
        out.site,out.buf,out.success⟩
    | cons x tail =>
      have out := (before.same pb.mem).assembled (by simp)
      exact ⟨b,fun _ => safeLocal path.route,.ofLocal path.route,by rw [path.mem]; exact .refl,
        slots,⟨pb.ready,pb.rip,wide,out.descriptor.image.code body2000Found⟩,out,by rw [dword,yes]; rfl⟩

theorem guardedClosed (append : Overflow.GuardedAppendString) : GuardedClosed := by
  intro s xs ok site room space bp val buf
  obtain ⟨t,safe,route,_,out⟩ := onClosed (ok := ok) (xs := xs) (StringCall.guarded append)
    site room space bp val buf
  exact ⟨t,safe trivial,route,out⟩

theorem closed (append : Overflow.AppendString) : Closed := by
  intro s xs ok site room space bp val buf
  obtain ⟨t,_,route,_,out⟩ := onClosed (ok := ok) (xs := xs) (StringCall.ordinary append)
    site room space bp val buf
  exact ⟨t,route,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
