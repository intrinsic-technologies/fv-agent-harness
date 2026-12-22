import Harness.Proofs.ProcessResultsListAppend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body19ce)
open Controller (word natWord)
open Harness.Spec.Headline

variable {s : CPU} {off len : Nat} {e : ResultIO.Entry}

private theorem value {n : Nat} (bound : n ≤ 4096) : (word n).toInt = ↑n := by
  have sign : (word n).msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [natWord (by omega)]; omega)
  rw [BitVec.toInt_eq_toNat_of_msb sign,natWord (by omega)]

private theorem advance (site : Binary.Site body19ce s 0x1aad)
    (image : Loaded s.external) (row : Row s.external off e)
    (bound : off+72+len ≤ 4096) (idx : gpr s 3 = word off)
    (total : gpr s 12 = word (off+72+len)) (src : gpr s 15 = 0x100040350) :
    ∃ t, ToolsTrace.Cursor body19ce s t (if len = 0 then 0x1a70 else 0x1abb) ∧
      gpr t = setReg (setReg (gpr s) 0 72) 3 (word (off+72)) := by
  have addr := rowNat (off := off) (by omega)
  have read : DataReadable s (gpr s 3 + (gpr s 15 <<< 0) + 8) 2 := by
    rw [effective idx src]
    have eight : (8 : Word).toNat = 8 := rfl
    exact image.read (.inl (by rw [BitVec.toNat_add_of_lt] <;> omega))
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec site.tracked 0x1ab3
    (movzx_r32_m16_rex_effect_step_data 0x100001aad 0x42 (by decide) 0 (.sib 3 (some 15) 0 (.d8 8))
      (by decide) (by decide) (by decide))
    (movzx_r32_m16_rex_effect_exact_data 0x100001aad 0x42 (by decide) 0 (.sib 3 (some 15) 0 (.d8 8))
      (by decide) (by decide) (by decide))
    ⟨site.rip,read⟩ rfl rfl rfl rfl
  have got : gpr a 0 =
      ((memLoad s.external (gpr s 3 + (gpr s 15 <<< 0) + 8) 16).setWidth 32).setWidth 64 :=
    ea.writes
  rw [effective idx src,row.size] at got
  have ra : gpr a = setReg (gpr s) 0 72 :=
    written (s := s) (t := a) (d := 0) got (fun j ne =>
      ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
  obtain ⟨b,pb,eb⟩ := ToolsTrace.exec pa 0x1ab6
    (add_r64_r64_effect_step 0x100001ab3 0x48 0xc3 (by decide) (by decide))
    (add_r64_r64_effect_exact 0x100001ab3 0x48 0xc3 (by decide) (by decide))
    pa.rip rfl rfl rfl rfl
  have rb : gpr b = setReg (gpr a) 3 (gpr a 3 + gpr a 0) :=
    written (s := a) (t := b) (d := 3) eb.writes (fun j ne =>
      eb.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
  have plus : gpr a 3 + gpr a 0 = word (off+72) := by
    rw [ra]
    change gpr s 3 + 72 = _
    rw [idx]
    exact (BitVec.ofNat_add ..).symm
  rw [plus,ra] at rb
  obtain ⟨c,pc,ec⟩ := ToolsTrace.exec pb 0x1ab9
    (cmp_r64_r64_effect_step 0x100001ab6 0x4c 0xe3 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001ab6 0x4c 0xe3 (by decide) (by decide))
    pb.rip rfl rfl rfl rfl
  have rc : gpr c = gpr b := funext fun j =>
    ec.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have flags : CoreTransfer.status c = cmpSpec (gpr b 3) (gpr b 12) := sameFlags ec.flags
  have test : cond c 13 = decide ((gpr b 12).toInt ≤ (gpr b 3).toInt) := by
    rw [CoreTransfer.cond,condHolds_13,flags,Refine.cmpSpec_ge]
  have atEnd : gpr b 12 = word (off+72+len) := by rw [rb]; exact total
  have cursor : gpr b 3 = word (off+72) := by rw [rb]; rfl
  rw [cursor,atEnd,value bound,value (n := off+72) (by omega)] at test
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec pc (if cond c 13 then 0x1a70 else 0x1abb)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001ab9)
      (jcc_rel8_effect_step 0x100001ab9 13 0xb5) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001ab9)
      (jcc_rel8_effect_exact 0x100001ab9 13 0xb5) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    pc.rip rfl rfl rfl (by
      change (if cond c 13 then pcAt 0x1a70 else pcAt 0x1abb) = _
      cases cond c 13 <;> rfl)
  have rt : gpr t = gpr c := funext fun j =>
    et.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  refine ⟨t,?_,rt.trans (rc.trans rb)⟩
  rw [test] at pt
  by_cases last : len = 0
  · rw [decide_eq_true (by omega)] at pt
    rw [ite_eq_left last]
    exact pt
  · rw [decide_eq_false (by omega)] at pt
    rw [ite_eq_right last]
    exact pt

private theorem runRows {check : Prop} (append : StringCall check) (put : CharCall check)
    {raw xs : Bytes} {names : List ResultIO.Entry}
    (shape : Records raw names) (pos : 0 < raw.length) (bound : off+raw.length ≤ 4096)
    (site : Binary.Site body19ce s 0x1abb) (room : ToolsShared.Room s) (buf : Accum s xs)
    (data : Resident s.external (rowAddr off) raw) (idx : gpr s 3 = word off)
    (total : gpr s 12 = word (off+raw.length)) (base : gpr s 13 = 0x10000c000)
    (src : gpr s 15 = 0x100040350) :
    ∃ t, PathIf check s t ∧ Route s t ∧ Binary.Site body19ce t 0x1a70 ∧
      Accum t (xs ++ names.flatMap ResultIO.listEntry) ∧
      Changed s.external t.external (libraryWrites s) ∧ Keep s t [0,1,2,3,6,7,8,9,10,11] := by
  induction shape generalizing s off xs with
  | nil => exact False.elim (Nat.lt_irrefl _ pos)
  | @cons ino name rest dir tail len small clean shape ih =>
    obtain ⟨row,remain⟩ := readRow (dir := dir) len small clean data
    have size : off + (ino ++ [72,0,if dir then 4 else 8] ++ name ++
        List.replicate (61-name.length) 0 ++ rest).length = off+72+rest.length := by
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
      omega
    rw [size] at bound total
    obtain ⟨a,rowPath,out⟩ := appendRow append put site room buf row (by omega) idx base src
    obtain ⟨b,path,regs⟩ := advance (len := rest.length) (libSite out) out.buf.descriptor.image
      (row.move (t := a) (by omega) room out.frame) bound ((out.keep 3 (by decide)).trans idx)
      ((out.keep 12 (by decide)).trans total) ((out.keep 15 (by decide)).trans src)
    have keep : Keep s b [0,1,2,3,6,7,8,9,10,11] := by
      intro j ne
      have zero : j ≠ 0 := by intro eq; subst j; exact ne (by decide)
      have three : j ≠ 3 := by intro eq; subst j; exact ne (by decide)
      rw [regs,setReg,ite_eq_right three,setReg,ite_eq_right zero]
      apply out.keep
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne ⊢
      exact ⟨ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.2⟩
    have route := out.route.join (.ofLocal path.route)
    have safe := rowPath.after (safeLocal path.route)
    have frame : Changed s.external b.external (libraryWrites s) := by rw [path.mem]; exact out.frame
    have next := out.buf.same (t := b) path.mem
    rw [List.flatMap_cons,← List.append_assoc]
    by_cases last : rest.length = 0
    · rw [ite_eq_left last] at path
      have count := shape.size
      have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
      rw [empty,List.flatMap_nil,List.append_nil]
      exact ⟨b,safe,route,path.toSite,next,frame,keep⟩
    · rw [ite_eq_right last] at path
      have sp : stackPtr b = stackPtr s := keep 4 (by decide)
      have br : ToolsShared.Room b := by rw [ToolsShared.Room,sp]; exact room
      have addr := rowNat (off := off+72) (by omega)
      have bytes := frame.bytes remain (by omega)
        (fun _ _ _ => libraryOutside room (by omega) (by omega))
      have step : gpr b 3 = word (off+72) := by rw [regs]; rfl
      obtain ⟨t,tailPath,endPath,done,reply,changes,saved⟩ := ih (s := b) (off := off+72) (by omega)
        bound path.toSite br next bytes step ((keep 12 (by decide)).trans total)
        ((keep 13 (by decide)).trans base) ((keep 15 (by decide)).trans src)
      refine ⟨t,safe.join tailPath,route.join endPath,done,reply,frame.trans ?_,
        fun j ne => (saved j ne).trans (keep j ne)⟩
      unfold libraryWrites Spills at changes ⊢
      rw [sp] at changes
      exact changes

theorem guardedBatch (append : Overflow.GuardedAppendString) (put : Overflow.GuardedAppendChar) :
    GuardedBatch := by
  intro s xs raw names site room buf shape pos bound data idx total base src
  obtain ⟨t,safe,out⟩ := runRows (off := 0) (StringCall.guarded append) (CharCall.guarded put)
    shape pos (by omega) site room buf (by rw [rowAddr,bump_zero]; exact data) idx
    (by rw [Nat.zero_add]; exact total) base src
  exact ⟨t,safe trivial,out⟩

theorem batch (append : Overflow.AppendString) (put : Overflow.AppendChar) : Batch := by
  intro s xs raw names site room buf shape pos bound data idx total base src
  obtain ⟨t,_,out⟩ := runRows (off := 0) (StringCall.ordinary append) (CharCall.ordinary put)
    shape pos (by omega) site room buf (by rw [rowAddr,bump_zero]; exact data) idx
    (by rw [Nat.zero_add]; exact total) base src
  exact ⟨t,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
