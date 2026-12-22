import Harness.Proofs.HighAdmitCleanLib
import Harness.Proofs.HighAdmitProtectedLength
import Harness.Proofs.HighLinesGuard
import Harness.Proofs.ServiceObservableLibLength
import Harness.Proofs.ServiceHttpLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath ProtectedWalk CertStep CertWalk SafeReturn)
open Transport.HighLines (CheckedPath SafePC ReturnPath fixedStep returnStep stackStep)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt LibLayout libSpill)
open Ulib (cMove cNext cByte byteEq strlenCode strlenFound strlen_ret)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {xs : Bytes}
    {i n : Nat} {ra : Word} {vs : List Word}

theorem lengthGuard (h : At s 0x22c3) (val : (gpr s 0).toNat = n) :
    ∃ t, ProtectedPath s t (if n > 10 then 0x2339 else 0x22c9) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op22c3 h.wide) 0x22c7
    (pinned22c3 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op22c7 h.wide) 0x2339 0x22c9 7
    (pinned22c7 h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) 10 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq,val] at pt
  change ProtectedPath s t (if !decide (n ≤ 10) then 0x2339 else 0x22c9) at pt
  refine ⟨t,?_,gt.trans ga⟩
  by_cases ok : n ≤ 10
  · rw [decide_eq_true ok] at pt
    rw [ite_eq_right (Nat.not_lt_of_le ok)]
    exact pt
  · rw [decide_eq_false ok] at pt
    rw [ite_eq_left (Nat.lt_of_not_ge ok)]
    exact pt

structure Measured (s t : X86.State σ) (xs : Bytes) : Prop where
  walk : CheckedPath s t (Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat)
  here : At t (if xs.length > 10 then 0x2339 else 0x22c9)
  change : Binary.Change s t ((stackPtr s).toNat-16) (stackPtr s).toNat
  rsp : stackPtr t = stackPtr s
  out : gpr t 3 = gpr s 2
  base : dword t 14 = dword s 6
  ptr : gpr t 15 = gpr s 7
  saved : ∀ j ∈ ([5,12,13] : List Reg), gpr t j = gpr s j

variable [StackModel σ] [Separate σ]

theorem measure (h : At s 0x22b5) (b : Bank s 2 vs) (src : CStringAt s (gpr s 7) xs)
    (low : (gpr s 7).toNat + xs.length + 17 ≤ (stackPtr s).toNat) :
    ∃ t, Measured s t xs := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op22b5 h.wide) 0x22b8 3
    (gpr s 2) (pinned22b5 h.wide) h.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pa.edit (op := op22b8 h.wide) 0x22bb 14
    ((dword a 6).setWidth 64) (pinned22b8 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pd.edit (op := op22bb h.wide) 0x22be 15
    (gpr d 7) (pinned22bb h.wide) pd.ip rfl rfl
  have sp : gpr c 4 = gpr s 4 := by rw [gc,gd,ga]; rfl
  obtain ⟨u,call⟩ := pc.forget.call sp b.room 0xc8 0x22c3 0xffffde05
    (pinned22be h.wide) rfl rfl (by decide)
  have entry : Called s c u 0x22be 0xc8 0x22c3 := ⟨pc.forget,sp,call⟩
  have slot : DataWritable c (pushAddr c) 8 := by
    have addr : pushAddr c = pushAddr s := congrArg (fun p : Word => p - 8) sp
    rw [addr]
    exact b.room.of_external_eq pc.mem
  have edge := CertStep.ofStep pc.toAt (op22be h.wide) ⟨pc.ip,slot⟩ (pinned22be h.wide)
    (by decide) (by rw [call.rip]; decide) call.step
  have f := entry.frame b
  have delta := Binary.store entry.store (Nat.le_trans b.room.low MemoryLayout.limit_le)
  have dist : (stackPtr u).toNat + 8 = (stackPtr s).toNat := by
    rw [entry.sp]; exact pushNat b
  have push : Binary.Change s u ((stackPtr s).toNat-16) (stackPtr s).toNat :=
    delta.expand (by rw [← entry.sp]; omega) (by rw [← entry.sp]; exact Nat.le_of_eq dist)
  have addr : gpr u 7 = gpr s 7 := by rw [call.keep 7 (by decide),gc,gd,ga]; rfl
  have small := (stackPtr s).isLt
  have inputs : ∀ t : X86.State σ, t.external = libSpill u → CStringAt t (gpr u 7) xs := by
    intro t e
    have edit := librarySpill f.bank e
    rw [addr]
    exact ⟨src.src.move (push.then (edit.expand (by omega) (by omega)))
      (by rw [List.length_append,List.length_singleton]; omega) (by omega),src.clean⟩
  have layout := libraryLayout f (Nat.lt_of_lt_of_le (by decide) h.wide) strlenFound
  have length : ∃ v, ToolsArgs.Returned strlenCode u v (libSpill u) (BitVec.ofNat 64 xs.length) ∧
      CheckedPath u v (Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat) := by
    by_cases room : Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat
    · have sub : Launch.Machine.srcEnd ≤ (pushAddr u).toNat := by
        have step := pushNat f.bank
        omega
      obtain ⟨v,ret,cert⟩ := Transport.protectedStrlenRetAbove sub (by rw [f.bank.top]; decide)
        (f.site strlenFound) layout inputs (by rw [f.bank.top]; decide)
      exact ⟨v,ret,.fixed (Transport.CleanProtectedWalk.ofReturn cert ret)⟩
    · obtain ⟨v,ret,cert⟩ := Transport.certStrlenRet (f.site strlenFound) layout inputs
        (by rw [f.bank.top]; decide)
      exact ⟨v,ret,CertWalk.ofReturn cert ret,fun bound => False.elim (room bound)⟩
  obtain ⟨v,ret,cert⟩ := length
  have ch := librarySpill f.bank ret.mem
  have hi : floor + 8 ≤ (stackPtr u).toNat := f.bank.free.1
  have here : At v 0x22c3 := ⟨f.next ch (by
    exact Nat.le_trans (by decide : Launch.Machine.textEnd ≤ floor) (by omega)),
    ret.ready,h.wide,ret.rip.trans f.bank.top⟩
  obtain ⟨t,pt,gt⟩ := lengthGuard (n := xs.length) here
    (by rw [ret.value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
  have k := thenKept (singleKept call.keep) ret.saved
  have endsp : stackPtr t = stackPtr v := congrFun gt 4
  have checked : CheckedPath s t (Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat) := by
    refine ⟨pc.walk.join (.cons edge (cert.cert.join pt.walk)),?_⟩
    intro room
    have callChange := Binary.store call.mem (Nat.le_trans slot.low MemoryLayout.limit_le)
    rw [← call.sp] at callChange
    have above : Launch.Machine.srcEnd ≤ (stackPtr u).toNat := by
      omega
    exact ((pc.safe.join (stackStep edge call.rip callChange above)).join
      (cert.guarded room)).join pt.safe
  refine ⟨t,checked,pt.toAt,
    (push.then (ch.expand (by omega) (by omega))).then (.still pt.mem),
    by rw [endsp,ret.sp,entry.sp,pushAddr,BitVec.sub_add_cancel],?_,?_,?_,?_⟩
  · rw [gt,k 3 (by decide),gc,gd,ga]; rfl
  · have source : dword a 6 = dword s 6 := by rw [dword,ga]; rfl
    rw [dword,gt,k 14 (by decide),gc,gd,source]; exact low32 _
  · rw [gt,k 15 (by decide),gc,gd,ga]; rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with e|e|e <;> subst j <;> rw [gt,k _ (by decide),gc,gd,ga] <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
