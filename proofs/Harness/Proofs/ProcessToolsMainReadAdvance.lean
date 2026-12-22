import Harness.Proofs.ProcessToolsMainReadTest

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open Controller (word word32 natWord shrink32 widen32)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t origin : CPU} {body : Bool} {off got len : Nat}

private theorem advanceCounter
    (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0x70 0x110)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0x73 0x113) ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 + dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0x73 0x113)
    (add_r32_r32_rex_effect_step (pcAt (readPC body 0x70 0x110)) 0x41 0xc0 (by decide) (by decide))
    (add_r32_r32_rex_effect_exact (pcAt (readPC body 0x70 0x110)) 0x41 0xc0 (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,written (t := t) (s := s) (d := 8) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem nonzeroCL
    (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0x73 0x113))
    (cl : octet s 1 = 1) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0x75 0x115) ∧
      gpr t = gpr s ∧ cond t 4 = false := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0x75 0x115)
    (test_r8_r8_effect_step (pcAt (readPC body 0x73 0x113)) 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact (pcAt (readPC body 0x73 0x113)) 0xc9 (by decide) (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((octet s 1 &&& octet s 1) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,cl]
  rfl

private theorem backToLoop
    (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0x75 0x115))
    (nz : cond s 4 = false) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0x77 0x117) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0x77 0x117)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = pcAt (readPC body 0x75 0x115))
      (jcc_rel8_effect_step (pcAt (readPC body 0x75 0x115)) 4 (if body then 0x4f else 0x5e))
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by cases body <;> decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = pcAt (readPC body 0x75 0x115))
      (jcc_rel8_effect_exact (pcAt (readPC body 0x75 0x115)) 4 (if body then 0x4f else 0x5e))
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by cases body <;> decide) h.wide⟩))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by
      cases body
      · change (if cond s 4 then pcAt 0xd5 else pcAt 0x77) = _
        exact ite_eq_right (Bool.eq_false_iff.mp nz)
      · change (if cond s 4 then pcAt 0x166 else pcAt 0x117) = _
        exact ite_eq_right (Bool.eq_false_iff.mp nz))
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem signedWord {n : Nat} (h : n ≤ 4096) : (word n).toInt = (n : Int) := by
  have small : 2 * (word n).toNat < 2^64 := by rw [natWord (by omega)]; omega
  rw [BitVec.toInt_eq_toNat_of_lt small,natWord (by omega)]

theorem advanceRead (h : Binary.Site (readCode body) s (readPC body 0xaa 0x13b))
    (count : gpr s 8 = word off) (returned : gpr s 0 = word got)
    (offered : gpr s 2 = word len) (pos : 0 < got) (bound : got ≤ len) (cap : len ≤ 4096)
    (fits : off + got < 2^32) :
    ∃ t, ToolsTrace.Cursor (readCode body) s t (readPC body 0x77 0x117) ∧
      gpr t 8 = word (off+got) ∧ Keep s t [1,6,8] := by
  have ok : 0 < (gpr s 0).toInt ∧ (gpr s 0).toInt ≤ (gpr s 2).toInt := by
    rw [returned,offered,signedWord (Nat.le_trans bound cap),signedWord cap]
    omega
  obtain ⟨a,p,cl,keep⟩ := readTest h
  rw [ite_eq_left ok] at p cl
  obtain ⟨b,q,gb⟩ := advanceCounter p
  have cl' : octet b 1 = 1 := by rw [octet,gb]; exact cl
  obtain ⟨c,r,gc,nz⟩ := nonzeroCL q cl'
  obtain ⟨t,z,gt⟩ := backToLoop r nz
  have x : dword a 8 = word32 off := by
    rw [dword,keep 8 (by decide),count,shrink32 (by omega)]
  have y : dword a 0 = word32 got := by
    rw [dword,keep 0 (by decide),returned,shrink32 (by omega)]
  refine ⟨t,z,?_,?_⟩
  · rw [gt,gc,gb,x,y]
    change (BitVec.ofNat 32 off + BitVec.ofNat 32 got).setWidth 64 = _
    rw [← BitVec.ofNat_add]
    exact widen32 fits
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [gt,gc,gb,setReg,ite_eq_right ne.2.2]
    exact keep j (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨ne.1,ne.2.1⟩)

theorem stopRead (h : Binary.Site (readCode body) s (readPC body 0xaa 0x13b))
    (stop : (gpr s 0).toInt ≤ 0) :
    ∃ t, ToolsTrace.Cursor (readCode body) s t (readPC body 0xbc 0x14d) ∧
      octet t 1 = 0 ∧ Keep s t [1,6] := by
  have bad : ¬ (0 < (gpr s 0).toInt ∧ (gpr s 0).toInt ≤ (gpr s 2).toInt) :=
    by omega
  obtain ⟨t,k,cl,keep⟩ := readTest h
  rw [ite_eq_right bad] at k cl
  exact ⟨t,k,cl,keep⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
