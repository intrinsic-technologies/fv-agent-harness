import Harness.Proofs.ProcessResultsOverflowStrLimit
import Harness.Proofs.ProcessResultsOverflowClip
import Harness.Proofs.ProcessResultsOverflowStringCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (strCode strFound)
open Controller (word natWord)
variable {s a t u origin : CPU} {bs xs : Bytes} {off : Nat}

variable {src : Word} {n : Nat}

private theorem pc11d8 (h : ToolsTrace.Cursor strCode origin s 0x11d8) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11db ∧
      gpr t = setReg (gpr s) 8 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11db
    (mov_r64_r64_effect_step 0x1000011d8 0x49 0xd0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000011d8 0x49 0xd0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)⟩

private theorem pc11db (h : ToolsTrace.Cursor strCode origin s 0x11db) :
    ∃ t, ToolsTrace.Cursor strCode origin t 0x11de ∧
      gpr t = gpr s ∧ cond t 4 = (gpr s 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x11de
    (test_r64_r64_effect_step 0x1000011db 0x4d 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000011db 0x4d 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 8 &&& gpr s 8) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc11de (h : ToolsTrace.Cursor strCode origin s 0x11de) :
    ∃ t, ToolsTrace.Cursor strCode origin t (if cond s 4 then 0x1202 else 0x11e0) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1202 else 0x11e0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000011de) (jcc_rel8_effect_step 0x1000011de 4 0x22) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000011de) (jcc_rel8_effect_exact 0x1000011de 4 0x22) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1202 else pcAt 0x11e0) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem testStr (h : Binary.Site strCode s 0x11db) :
    ∃ t, ToolsTrace.Cursor strCode s t (if gpr s 8 = 0 then 0x1202 else 0x11e0) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ea,z⟩ := pc11db h.tracked
  obtain ⟨t,pt,et⟩ := pc11de pa
  simp only [z,beq_iff_eq] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem clipStr (p : Binary.Site strCode s 0x11d8) (desc : Descriptor s)
    (stk : stack s) (ptr : gpr s 7 = 0x10000c000) (old : gpr s 0 = word off)
    (area : 0x100003000 ≤ src.toNat ∧ src.toNat + n ≤ 0x100047000)
    (sep : 0x100030200 ≤ src.toNat ∨ src.toNat + n ≤ 0x10002c200)
    (read : gpr s 6 = src)
    (space : gpr s 2 = word (16384 - off)) (over : 16384 - off < n)
    (req : (gpr s 1).toNat = n) :
    ∃ t, Copied strCode 0x1202 8 s t off := by
  obtain ⟨a,pa,ea⟩ := pc11d8 p.tracked
  obtain ⟨u,pu,eu⟩ := testStr pa.toSite
  have amt : gpr a 8 = word (16384-off) := by rw [ea]; exact space
  have keep : Keep s u [0,1,2,8,9,10] := by
    intro i ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [eu,ea,setReg,ite_eq_right ne.2.2.2.1]
  have len : gpr u 2 = word (16384-off) := by rw [eu,ea]; exact space
  by_cases zero : gpr a 8 = 0
  · rw [ite_eq_left zero] at pu
    exact ⟨u,(pa.join pu).route,pu.toSite,by rw [(pa.join pu).mem]; exact .refl,
      keep,by rw [eu]; exact amt⟩
  rw [ite_eq_right zero] at pu
  have pos : off < 16384 := by
    by_cases small : off < 16384
    · exact small
    exact False.elim (zero (amt.trans (by rw [show 16384 - off = 0 by omega]; rfl)))
  have sp : stackPtr u = stackPtr s := keep 4 (by decide)
  have live : Loaded u.external := by rw [(pa.join pu).mem]; exact desc.image
  have slot : stack u := by unfold stack pushAddr; rw [sp]; exact stk
  obtain ⟨bs,h,size⟩ := input live slot pos area sep (Nat.le_of_lt over)
    ((keep 6 (by decide)).trans read) len
  have dst : gpr u 7 = 0x10000c000 := (keep 7 (by decide)).trans ptr
  have offU : gpr u 0 = word off := by rw [eu,ea]; exact old
  have base : memLoad u.external 0x10000c000 64 = replyBufferAddr := by
    rw [(pa.join pu).mem]; exact desc.ptr
  have longer : (gpr u 2).toNat < (gpr u 1).toNat := by
    rw [len,natWord (by omega),eu,ea]
    change 16384 - off < (gpr s 1).toNat
    rw [req]; exact over
  obtain ⟨t,r⟩ := clippedString pu.toSite h dst offU base (by omega)
    (by rw [size,eu,amt]) longer
  have copy : Copied strCode 0x1202 8 u t off :=
    ⟨r.path,r.site,by rw [← size]; exact r.frame,r.keep,by rw [← size]; exact r.count⟩
  exact ⟨t,copy.prepend (pa.join pu) keep⟩

private theorem addStr : AddLength strCode 0x1202 0x1206 8 := by
  intro s off n p live ptr got len fits
  exact stringUpdated p live ptr got len fits

theorem storeStr (p : Binary.Site strCode s 0x11ab) (buf : Accum s xs)
    (stk : stack s) (ptr : gpr s 7 = 0x10000c000)
    (area : 0x100003000 ≤ src.toNat ∧ src.toNat + bs.length ≤ 0x100047000)
    (sep : 0x100030200 ≤ src.toNat ∨ src.toNat + bs.length ≤ 0x10002c200)
    (data : Resident s.external src bs) (read : gpr s 6 = src) (req : gpr s 1 = word bs.length) :
    ∃ t, Stored strCode 0x1206 s t (xs ++ bs) := by
  by_cases fits : xs.length < 16384 ∧ xs.length + bs.length ≤ 16384
  · have base : replyBufferAddr.toNat = 0x10002c200 := rfl
    have start := bump_nat replyBufferAddr xs.length (by omega)
    have h : StringArgs s src (bump replyBufferAddr xs.length) bs :=
      ⟨buf.descriptor.image,stk,data,area,by omega,by omega,read,req⟩
    obtain ⟨t,r⟩ := putString p h ptr (buf.partial (Nat.le_of_lt fits.1)) fits.1 fits.2
    exact ⟨t,r.path,r.site,.fit r.buf,r.frame.widen (fun _ hit => Or.inl hit),r.keep⟩
  have size : (gpr s 1).toNat = bs.length := by rw [req,natWord (by omega)]
  obtain ⟨a,pa,old,space,requested,num,keep⟩ :=
    strLimit p buf.descriptor.image ptr (count buf) buf.descriptor.cap (by omega)
  rw [size] at pa
  have ha : Accum a xs := buf.same pa.mem
  have ptrA := (keep 7 (by decide)).trans ptr
  by_cases over : 16384 - min xs.length 16384 < bs.length
  · rw [ite_eq_left over] at pa
    obtain ⟨u,pu,mark⟩ := strFlag pa.toSite ha.descriptor (count ha) ptrA
    have sp : stackPtr u = stackPtr s := (congrFun mark.regs 4).trans (keep 4 (by decide))
    have room : stack u := by unfold stack pushAddr; rw [sp]; exact stk
    obtain ⟨t,h⟩ := clipStr (off := min xs.length 16384) pu mark.desc room (by rw [mark.regs,ptrA])
      (by rw [mark.regs,old]) area sep
      (by rw [mark.regs,keep 6 (by decide),read]) (by rw [mark.regs,space]) over
      (by rw [mark.regs,requested,size])
    have slot : stack a := by
      have spA : stackPtr a = stackPtr s := keep 4 (by decide)
      unfold stack pushAddr; rw [spA]; exact stk
    obtain ⟨v,out⟩ := h.finish (ys := xs ++ bs) addStr mark slot ptrA
      (by omega) (by rw [List.length_append]; omega)
    exact ⟨v,out.prepend pa keep⟩
  rw [ite_eq_right over] at pa
  have sat : 16384 ≤ xs.length := by omega
  have nil : bs = [] := List.length_eq_zero_iff.mp (by omega)
  have zero : gpr a 8 = 0 := by rw [num,req,nil]; rfl
  obtain ⟨u,pu,eu⟩ := testStr pa.toSite
  rw [ite_eq_left zero] at pu
  obtain ⟨t,out⟩ := unchanged addStr pu.toSite (ha.same pu.mem) sat
    (by rw [eu,ptrA]) (by rw [eu,zero])
  rw [nil,List.append_nil]
  exact ⟨t,out.prepend (pa.join pu) (fun i hi => (congrFun eu i).trans (keep i hi))⟩

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
