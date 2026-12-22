import Harness.Proofs.HighAdmitCleanLib
import Harness.Proofs.HighHttpParts
import Harness.Proofs.HighHttpCompare

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Secure (globalEnd)
open ToolsArgs (libSpill CStringAt)

variable {s t : Slot.CPU} {xs ys : Bytes} {k : Nat}

theorem statusResultCert (h : At s 0x1c21) :
    ∃ t, ProtectedPath s t (if dword s 0 = 0 then 0x1c29 else 0x2164) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1c21 h.wide) 0x1c23
    (pinned1c21 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1c23 h.wide) 0x2164 0x1c29 5
    (pinned1c23 h.wide) pa.ip rfl rfl
  have zf : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self] at pt
  have site : (if !(dword s 0 == 0) then 0x2164 else 0x1c29 : Nat) =
      (if dword s 0 = 0 then 0x1c29 else 0x2164) := by simp
  rw [site] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem statusCompareCert (q : FrameAt s 0x1c09) (line : LineData s xs ys k) :
    ∃ t, LocalPath s t (if xs.take 13 = statusText then 0x1c29 else 0x2164) 0 ∧ Kept s t := by
  have h := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1c09 h.wide) 0x1c10 7 lineBuf
    (pinned1c09 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1c10 h.wide) 0x1c17 6 (pcAt 0x276d5)
    (pinned1c10 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1c17 h.wide) 0x1c1c 2 13
    (pinned1c17 h.wide) pb.ip rfl rfl
  have sp : gpr c 4 = gpr s 4 := by rw [gc,gb,ga]; rfl
  obtain ⟨u,call⟩ := pc.forget.call sp q.point.bank.room 0x10d 0x1c21 0xffffe4ec
    (pinned1c1c h.wide) rfl rfl (by decide)
  have entry : Called s c u 0x1c1c 0x10d 0x1c21 := ⟨pc.forget,sp,call⟩
  have f := entry.frame q.point.bank
  have edge := CertStep.ofStep pc.toAt (op1c1c h.wide)
    ⟨pc.ip,(q.point.bank.same sp pc.mem).room⟩ (pinned1c1c h.wide)
    (by decide) (by rw [call.rip]; decide) call.step
  have dist : (stackPtr u).toNat + 8 = (stackPtr s).toNat := by
    rw [entry.sp]; exact pushNat q.point.bank
  have high := q.point.high
  have delta := Binary.store entry.store (Nat.le_trans q.point.bank.room.low MemoryLayout.limit_le)
  rw [← entry.sp] at delta
  have push : Binary.Change s u globalEnd (stackPtr s).toNat :=
    delta.expand (by omega) (Nat.le_of_eq dist)
  have str : CStringAt s (pcAt 0x276d5) statusText := q.ro.string ref276d5 (by decide)
  have d : gpr u 7 = lineBuf := by rw [call.keep 7 (by decide),gc,gb,ga]; rfl
  have src : gpr u 6 = pcAt 0x276d5 := by rw [call.keep 6 (by decide),gc,gb]; rfl
  have len : gpr u 2 = BitVec.ofNat 64 statusText.length := by rw [call.keep 2 (by decide),gc]; rfl
  have inputs : ∀ v : Slot.CPU, v.external = libSpill u →
      CStringAt v (gpr u 7) xs ∧ CStringAt v (gpr u 6) statusText := by
    intro v e
    have ch := push.then ((librarySpill f.bank e).expand (by omega) (by omega))
    rw [d,src]
    have room := line.room
    have fit : lineBuf.toNat + 8193 ≤ globalEnd := by decide
    exact ⟨⟨line.src.src.move ch (by rw [List.length_append,List.length_singleton]; omega)
      (by decide),line.src.clean⟩,⟨str.src.move ch (by decide) (by decide),str.clean⟩⟩
  have layout := libraryLayout f (Nat.lt_of_lt_of_le (by decide) h.wide) Ulib.strncmpFound
  have safe : SafeReturn (stackTop u) := by rw [entry.target]; decide
  obtain ⟨v,r,ret,cert,equiv⟩ :=
    protectedStrncmpRet (by
      have below := pushNat f.bank
      change globalEnd ≤ _
      omega) (by rw [entry.target]; decide) safe
      (f.site Ulib.strncmpFound) layout inputs len (by decide)
  have spill := Binary.store call.mem
    (Nat.le_trans (q.point.bank.same sp pc.mem).room.low MemoryLayout.limit_le)
  rw [← call.sp] at spill
  have save := HighLines.stackStep edge call.rip spill (by change globalEnd ≤ _; omega)
  have ch := push.then ((librarySpill f.bank ret.mem).expand (by omega) (by omega))
  have here : At v 0x1c21 := ⟨q.point.toFrame.next ch (by decide),ret.ready,h.wide,
    ret.rip.trans f.bank.top⟩
  have kept := thenKept (singleKept call.keep) ret.saved
  have fixed : Kept s v := by
    intro j mem
    have off := (show ∀ j ∈ preserved, j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 7 by decide) j mem
    rw [kept j mem,gc,gb,ga,setReg,ite_eq_right off.1,setReg,ite_eq_right off.2.1,
      setReg,ite_eq_right off.2.2]
  have spv : stackPtr v = stackPtr s := by rw [ret.sp,entry.sp,pushAddr,BitVec.sub_add_cancel]
  have step : LocalPath s v 0x1c21 0 :=
    ⟨⟨entry.walk.join ret.path.path,q.next here ch (by decide) spv (fixed 5 (by decide)),
      spv,fixed 5 (by decide),ch⟩,.fixed (pc.safe.join (save.join (CleanProtectedWalk.ofReturn cert ret)))⟩
  obtain ⟨t,pt,gt⟩ := statusResultCert here
  have iff' : dword v 0 = 0 ↔ xs.take 13 = statusText := by
    rw [dword,ret.value,Http.Cpu.low32]; exact equiv
  simp only [iff'] at pt
  exact ⟨t,step.later pt (congrFun gt 4) (congrFun gt 5),fun j hj => by rw [gt]; exact fixed j hj⟩

theorem statusWalk : StatusWalk := by
  intro s xs ys k q line
  exact statusCompareCert q line

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
