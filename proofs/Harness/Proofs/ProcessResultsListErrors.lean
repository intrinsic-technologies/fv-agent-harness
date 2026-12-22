import Harness.Proofs.ProcessResultsListHelpers

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body19ce body1e7f body1e7fFound)
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline
open Controller.UTF8 (sameBytes)

variable {check : Prop} {s p : CPU} {c : Region} {pc ret : Nat} {name : String} {xs path : Bytes} {v arg : Word}

private theorem invokeError (err : ReportCall check) (cursor : ToolsTrace.Cursor c s p pc)
    (regs : gpr p = setReg (setReg (gpr s) 7 arg) 6 v)
    (room : ToolsShared.Room s) (low : 0x103ef0120 ≤ (stackPtr s).toNat) (buf : Accum s xs)
    (msg : Message arg (literal name)) (src : ToolsArgs.CStringAt s 0x10002c0d0 path)
    (short : path.length ≤ 299) (small : (pcAt ret).toNat < memoryLimit Mem)
    (push : DataWritable p (pushAddr p) 8 → ∃ a, ToolsTrace.Pushed p a 0x2270 (pcAt ret))
    (late : 0x1000019ce ≤ (pcAt c.base).toNat := by decide)
    (clear : pcAt pc ≠ ToolIO.toolArgsReturnPC ∧ pcAt pc ≠ ToolIO.dispatchPC := by decide) :
    ∃ t, PathIf check s t ∧ ErrorReturn s t ret (xs ++ ResultIO.failure name path v.toInt) := by
  have sp : stackPtr p = stackPtr s := by change gpr p 4 = _; rw [regs]; rfl
  have pr : ToolsShared.Room p := by rw [ToolsShared.Room,sp]; exact room
  have before := buf.same cursor.mem
  obtain ⟨a,call⟩ := push (before.descriptor.image.write (.inr (by
    have := pr.push
    unfold ToolsShared.Room at pr
    omega)))
  have method : Message (gpr p 7) (literal name) := by rw [regs]; exact msg
  obtain ⟨t,out,safe⟩ := err (name := name) (path := path) call small pr (by rw [sp]; exact low) before method
    (show gpr p 6 = v by rw [regs]; rfl) ⟨sameBytes src.src cursor.mem,src.clean⟩ short
  refine ⟨t,fun h => safeCall cursor call (safe h) late clear,(Route.ofLocal cursor.route).join out.route,out.ready,out.rip,out.buf,?_,?_⟩
  · have frame := out.frame
    unfold errorFootprint Spills at frame ⊢
    rw [cursor.mem,sp] at frame
    exact frame
  · intro j ne
    have a6 : j ≠ 6 := by intro e; subst j; exact ne (by decide)
    have a7 : j ≠ 7 := by intro e; subst j; exact ne (by decide)
    rw [out.keep j ne,regs]
    simp only [setReg,ite_eq_right a6,ite_eq_right a7]

private theorem onFailure (err : ReportCall check) (site : Binary.Site body19ce s 0x1af0)
    (room : ToolsShared.Room s) (low : 0x103ef0120 ≤ (stackPtr s).toNat) (buf : Accum s xs)
    (src : ToolsArgs.CStringAt s 0x10002c0d0 path) (short : path.length ≤ 299) :
    ∃ t, PathIf check s t ∧ ErrorReturn s t 0x1aff
      (xs ++ ResultIO.failure "getdents64" path (gpr s 12).toInt) := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1af7
    (lea_r64_effect_step 0x100001af0 0x48 (by decide) 7 (.rip 0x15fb) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001af0 0x48 (by decide) 7 (.rip 0x15fb) (by decide) (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have ra : gpr a = setReg (gpr s) 7 0x1000030f2 :=
    written (s := s) (t := a) (d := 7) ea.writes (fun j ne =>
      ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
  obtain ⟨p,pp,ep⟩ := ToolsTrace.exec pa 0x1afa
    (mov_r64_r64_effect_step 0x100001af7 0x4c 0xe6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001af7 0x4c 0xe6 (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have rp : gpr p = setReg (gpr a) 6 (gpr a 12) :=
    written (s := a) (t := p) (d := 6) ep.writes (fun j ne =>
      ep.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  exact invokeError (v := gpr s 12) (ret := 0x1aff) (name := "getdents64")
    err pp (by rw [rp,ra]; rfl) room low buf Message.namegetdents64
    src short (by decide) (fun w =>
      ToolsTrace.direct pp.toSite w 0x2270 0x1aff 0x771 rfl rfl rfl rfl (by decide))

private theorem onDenied (err : ReportCall check) (site : Binary.Site body1e7f s 0x1ec2)
    (room : ToolsShared.Room s) (low : 0x103ef0120 ≤ (stackPtr s).toNat) (buf : Accum s [])
    (src : ToolsArgs.CStringAt s 0x10002c0d0 path) (short : path.length ≤ 299) :
    ∃ t, PathIf check s t ∧ ErrorReturn s t 0x2085
      (ResultIO.failure "open" path (gpr s 14).toInt) := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1ec9
    (lea_r64_effect_step 0x100001ec2 0x48 (by decide) 7 (.rip 0x11a4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001ec2 0x48 (by decide) 7 (.rip 0x11a4) (by decide) (by decide) (by decide))
    site.rip rfl rfl rfl rfl
  have ra : gpr a = setReg (gpr s) 7 0x10000306d :=
    written (s := s) (t := a) (d := 7) ea.writes (fun j ne =>
      ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
  obtain ⟨p,pp,ep⟩ := ToolsTrace.exec pa 0x1ecc
    (mov_r64_r64_effect_step 0x100001ec9 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ec9 0x4c 0xf6 (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have rp : gpr p = setReg (gpr a) 6 (gpr a 14) :=
    written (s := a) (t := p) (d := 6) ep.writes (fun j ne =>
      ep.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
  obtain ⟨b,safe,out⟩ := invokeError (v := gpr s 14) (ret := 0x1ed1) (name := "open")
    err pp (by rw [rp,ra]; rfl) room low buf Message.nameopen src short (by decide) (fun w =>
      ToolsTrace.direct pp.toSite w 0x2270 0x1ed1 0x39f rfl rfl rfl rfl (by decide))
  have last : Binary.Site body1e7f b 0x1ed1 :=
    ⟨out.ready,out.rip,wide,out.buf.descriptor.image.code body1e7fFound⟩
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec last.tracked 0x2085
    (jmp_rel32_effect_step_data 0x100001ed1 0x1af (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100001ed1 0x1af (Nat.lt_of_lt_of_le (by decide) wide))
    last.rip rfl rfl rfl rfl
  refine ⟨t,safe.after (safeLocal pt.route),out.route.append pt.route,pt.ready,pt.rip,out.buf.same pt.mem,
    by rw [pt.mem]; exact out.frame,?_⟩
  intro j ne
  have kept : gpr t j = gpr b j :=
    et.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  exact kept.trans (out.keep j ne)

theorem guardedFailed (err : GuardedErrorCall) : GuardedFailed := by
  intro s xs path site room low buf src short
  obtain ⟨t,safe,out⟩ := onFailure (ReportCall.guarded err) site room low buf src short
  exact ⟨t,safe trivial,out⟩

theorem guardedDenied (err : GuardedErrorCall) : GuardedDenied := by
  intro s path site room low buf src short
  obtain ⟨t,safe,out⟩ := onDenied (ReportCall.guarded err) site room low buf src short
  exact ⟨t,safe trivial,out⟩

theorem failed (err : ErrorCall) : Failed := by
  intro s xs path site room low buf src short
  obtain ⟨t,_,out⟩ := onFailure (ReportCall.ordinary err) site room low buf src short
  exact ⟨t,out⟩

theorem denied (err : ErrorCall) : Denied := by
  intro s path site room low buf src short
  obtain ⟨t,_,out⟩ := onDenied (ReportCall.ordinary err) site room low buf src short
  exact ⟨t,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
