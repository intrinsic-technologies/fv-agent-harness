import Harness.Proofs.HighHttpInline
import Harness.Proofs.HighHttpParser
import Harness.Proofs.HighHttpStatus
import Harness.Proofs.HighHttpChunks
import Harness.Proofs.HighHttpCount
import Harness.Proofs.HighHttpCalls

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
open JobChannel.Harness (literal)
open Secure (globalEnd)
open ToolsArgs (CStringAt)
open Ulib (cByte cMove byteEq)

variable {s t u : Slot.CPU} {i j k n len : Nat} {h : Fields} {xs ys name value v rest : Bytes}
    {b : Bool} {env : Origin}

section
variable {ans : Option Fields}

def HandledCert (s : Slot.CPU) (n : Nat) : Option Fields → Prop
  | none => ∃ t, LocalPath s t 0x2164 56 ∧ gpr t 13 = 0
  | some a => ∃ t, LocalPath s t 0x2060 56 ∧ Pending t n a

theorem HandledCert.before (r : HandledCert t n ans) (a : LocalPath s t j k)
    (small : k ≤ 56 := by decide) : HandledCert s n ans := by
  cases ans <;> unfold HandledCert at r ⊢ <;> obtain ⟨u,p,data⟩ := r <;>
    exact ⟨u,(a.widen 56 small).then p,data⟩

theorem HandledCert.reject (p : LocalPath s t 0x2161 k)
    (small : k ≤ 56 := by decide) : HandledCert s n none := by
  have h := p.here.point.here
  obtain ⟨u,pu,gu⟩ := (ProtectedPath.start h).edit (op := op2161 h.wide) 0x2164 13
    ((dword t 13 ^^^ dword t 13).setWidth 64) (pinned2161 h.wide) h.ip rfl rfl
  rw [BitVec.xor_self] at gu
  exact ⟨u,(p.widen 56 small).later pu (by change gpr u 4 = _; rw [gu]; rfl) (by rw [gu]; rfl),
    by rw [gu]; rfl⟩

theorem HandledCert.pass (p : LocalPath s t 0x2060 k) (fields : Pending t n h)
    (small : k ≤ 56 := by decide) : HandledCert s n (some h) := ⟨t,p.widen 56 small,fields⟩

theorem HandledCert.failure (p : LocalPath s t 0x2164 k) (zero : gpr t 13 = 0)
    (small : k ≤ 56 := by decide) : HandledCert s n none := ⟨t,p.widen 56 small,zero⟩

end

theorem trailerCallCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x1e89)
    (str : CStringAt s (gpr s 14) xs) (fit : (gpr s 14).toNat + xs.length + 1 ≤ globalEnd) :
    ∃ t, LocalPath s t 0x1e98 0 ∧ Kept s t ∧ gpr t 0 = boolWord (equal xs (literal "trailer")) := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1e89 p.wide) 0x1e8c 7 (gpr s 14)
    (pinned1e89 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1e8c p.wide) 0x1e93 6 (pcAt 0x27204)
    (pinned1e8c p.wide) pa.ip rfl rfl
  have start : LocalPath s b 0x1e93 0 :=
    .path q pb (by change gpr b 4 = _; rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have left : gpr b 7 = gpr s 14 := by rw [gb,ga]; rfl
  have right : gpr b 6 = pcAt 0x27204 := by rw [gb]; rfl
  obtain ⟨c,push⟩ := pb.toAt.call start.here.point.bank.room 0x2261 0x1e98 0x3c9
    (pinned1e93 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep pb.toAt (op1e93 p.wide) ⟨pb.ip,start.here.point.bank.room⟩
    (pinned1e93 p.wide) (by decide) (by rw [push.rip]; decide) push.step
  have src : CStringAt b (gpr b 7) xs := by rw [left]; exact cMove str pb.mem
  have ref : CStringAt b (gpr b 6) (literal "trailer") := by
    rw [right]; exact start.here.ro.string ref27204 (by decide)
  obtain ⟨t,run,k,out⟩ := equalFromCert eqWalk start.here push cert (by decide) (by decide) src ref
    (by rw [left]; exact fit) (by rw [right]; decide)
  refine ⟨t,start.then run,?_,out⟩
  intro j m
  have off := (show ∀ j ∈ preserved, j ≠ 6 ∧ j ≠ 7 by decide) j m
  rw [k j m,gb,ga,setReg,ite_eq_right off.1,setReg,ite_eq_right off.2]

theorem upgradeCallCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x1ea0)
    (str : CStringAt s (gpr s 14) xs) (fit : (gpr s 14).toNat + xs.length + 1 ≤ globalEnd) :
    ∃ t, LocalPath s t 0x1eaf 0 ∧ Kept s t ∧ gpr t 0 = boolWord (equal xs (literal "upgrade")) := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1ea0 p.wide) 0x1ea3 7 (gpr s 14)
    (pinned1ea0 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1ea3 p.wide) 0x1eaa 6 (pcAt 0x27710)
    (pinned1ea3 p.wide) pa.ip rfl rfl
  have start : LocalPath s b 0x1eaa 0 :=
    .path q pb (by change gpr b 4 = _; rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have left : gpr b 7 = gpr s 14 := by rw [gb,ga]; rfl
  have right : gpr b 6 = pcAt 0x27710 := by rw [gb]; rfl
  obtain ⟨c,push⟩ := pb.toAt.call start.here.point.bank.room 0x2261 0x1eaf 0x3b2
    (pinned1eaa p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep pb.toAt (op1eaa p.wide) ⟨pb.ip,start.here.point.bank.room⟩
    (pinned1eaa p.wide) (by decide) (by rw [push.rip]; decide) push.step
  have src : CStringAt b (gpr b 7) xs := by rw [left]; exact cMove str pb.mem
  have ref : CStringAt b (gpr b 6) (literal "upgrade") := by
    rw [right]; exact start.here.ro.string ref27710 (by decide)
  obtain ⟨t,run,k,out⟩ := equalFromCert eqWalk start.here push cert (by decide) (by decide) src ref
    (by rw [left]; exact fit) (by rw [right]; decide)
  refine ⟨t,start.then run,?_,out⟩
  intro j m
  have off := (show ∀ j ∈ preserved, j ≠ 6 ∧ j ≠ 7 by decide) j m
  rw [k j m,gb,ga,setReg,ite_eq_right off.1,setReg,ite_eq_right off.2]

theorem locationCallCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x1eb7)
    (str : CStringAt s (gpr s 14) xs) (fit : (gpr s 14).toNat + xs.length + 1 ≤ globalEnd) :
    ∃ t, LocalPath s t 0x1ec6 0 ∧ Kept s t ∧ gpr t 0 = boolWord (equal xs (literal "location")) := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1eb7 p.wide) 0x1eba 7 (gpr s 14)
    (pinned1eb7 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1eba p.wide) 0x1ec1 6 (pcAt 0x27389)
    (pinned1eba p.wide) pa.ip rfl rfl
  have start : LocalPath s b 0x1ec1 0 :=
    .path q pb (by change gpr b 4 = _; rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have left : gpr b 7 = gpr s 14 := by rw [gb,ga]; rfl
  have right : gpr b 6 = pcAt 0x27389 := by rw [gb]; rfl
  obtain ⟨c,push⟩ := pb.toAt.call start.here.point.bank.room 0x2261 0x1ec6 0x39b
    (pinned1ec1 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep pb.toAt (op1ec1 p.wide) ⟨pb.ip,start.here.point.bank.room⟩
    (pinned1ec1 p.wide) (by decide) (by rw [push.rip]; decide) push.step
  have src : CStringAt b (gpr b 7) xs := by rw [left]; exact cMove str pb.mem
  have ref : CStringAt b (gpr b 6) (literal "location") := by
    rw [right]; exact start.here.ro.string ref27389 (by decide)
  obtain ⟨t,run,k,out⟩ := equalFromCert eqWalk start.here push cert (by decide) (by decide) src ref
    (by rw [left]; exact fit) (by rw [right]; decide)
  refine ⟨t,start.then run,?_,out⟩
  intro j m
  have off := (show ∀ j ∈ preserved, j ≠ 6 ∧ j ≠ 7 by decide) j m
  rw [k j m,gb,ga,setReg,ite_eq_right off.1,setReg,ite_eq_right off.2]

theorem compactCallCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x1f54)
    (str : CStringAt s (gpr s 12) xs) (fit : (gpr s 12).toNat + xs.length + 1 ≤ globalEnd) :
    ∃ t, LocalPath s t 0x1f63 0 ∧ Kept s t ∧ gpr t 0 = boolWord (equal xs (literal "application/json;charset=utf-8")) := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1f54 p.wide) 0x1f57 7 (gpr s 12)
    (pinned1f54 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1f57 p.wide) 0x1f5e 6 (pcAt 0x2743b)
    (pinned1f57 p.wide) pa.ip rfl rfl
  have start : LocalPath s b 0x1f5e 0 :=
    .path q pb (by change gpr b 4 = _; rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have left : gpr b 7 = gpr s 12 := by rw [gb,ga]; rfl
  have right : gpr b 6 = pcAt 0x2743b := by rw [gb]; rfl
  obtain ⟨c,push⟩ := pb.toAt.call start.here.point.bank.room 0x2261 0x1f63 0x2fe
    (pinned1f5e p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep pb.toAt (op1f5e p.wide) ⟨pb.ip,start.here.point.bank.room⟩
    (pinned1f5e p.wide) (by decide) (by rw [push.rip]; decide) push.step
  have src : CStringAt b (gpr b 7) xs := by rw [left]; exact cMove str pb.mem
  have ref : CStringAt b (gpr b 6) (literal "application/json;charset=utf-8") := by
    rw [right]; exact start.here.ro.string ref2743b (by decide)
  obtain ⟨t,run,k,out⟩ := equalFromCert eqWalk start.here push cert (by decide) (by decide) src ref
    (by rw [left]; exact fit) (by rw [right]; decide)
  refine ⟨t,start.then run,?_,out⟩
  intro j m
  have off := (show ∀ j ∈ preserved, j ≠ 6 ∧ j ≠ 7 by decide) j m
  rw [k j m,gb,ga,setReg,ite_eq_right off.1,setReg,ite_eq_right off.2]

theorem identityCallCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x2042)
    (str : CStringAt s (gpr s 12) xs) (fit : (gpr s 12).toNat + xs.length + 1 ≤ globalEnd) :
    ∃ t, LocalPath s t 0x2051 0 ∧ Kept s t ∧ gpr t 0 = boolWord (equal xs (literal "identity")) := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op2042 p.wide) 0x2045 7 (gpr s 12)
    (pinned2042 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op2045 p.wide) 0x204c 6 (pcAt 0x27609)
    (pinned2045 p.wide) pa.ip rfl rfl
  have start : LocalPath s b 0x204c 0 :=
    .path q pb (by change gpr b 4 = _; rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have left : gpr b 7 = gpr s 12 := by rw [gb,ga]; rfl
  have right : gpr b 6 = pcAt 0x27609 := by rw [gb]; rfl
  obtain ⟨c,push⟩ := pb.toAt.call start.here.point.bank.room 0x2261 0x2051 0x210
    (pinned204c p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep pb.toAt (op204c p.wide) ⟨pb.ip,start.here.point.bank.room⟩
    (pinned204c p.wide) (by decide) (by rw [push.rip]; decide) push.step
  have src : CStringAt b (gpr b 7) xs := by rw [left]; exact cMove str pb.mem
  have ref : CStringAt b (gpr b 6) (literal "identity") := by
    rw [right]; exact start.here.ro.string ref27609 (by decide)
  obtain ⟨t,run,k,out⟩ := equalFromCert eqWalk start.here push cert (by decide) (by decide) src ref
    (by rw [left]; exact fit) (by rw [right]; decide)
  refine ⟨t,start.then run,?_,out⟩
  intro j m
  have off := (show ∀ j ∈ preserved, j ≠ 6 ∧ j ≠ 7 by decide) j m
  rw [k j m,gb,ga,setReg,ite_eq_right off.1,setReg,ite_eq_right off.2]

theorem trailerTestCert {v : Bool} (p : At s 0x1e98) (out : gpr s 0 = boolWord v) :
    ∃ t, ProtectedPath s t (if v then 0x2161 else 0x1ea0) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op1e98 p.wide) 0x1e9a (pinned1e98 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1e9a p.wide) 0x2161 0x1ea0 5
    (pinned1e9a p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self,dword,out,boolWord_eq] at pt
  exact ⟨t,by cases v <;> exact pt,gt.trans ga⟩

theorem upgradeTestCert {v : Bool} (p : At s 0x1eaf) (out : gpr s 0 = boolWord v) :
    ∃ t, ProtectedPath s t (if v then 0x2161 else 0x1eb7) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op1eaf p.wide) 0x1eb1 (pinned1eaf p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1eb1 p.wide) 0x2161 0x1eb7 5
    (pinned1eb1 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self,dword,out,boolWord_eq] at pt
  exact ⟨t,by cases v <;> exact pt,gt.trans ga⟩

theorem locationTestCert {v : Bool} (p : At s 0x1ec6) (out : gpr s 0 = boolWord v) :
    ∃ t, ProtectedPath s t (if v then 0x1ece else 0x2060) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op1ec6 p.wide) 0x1ec8 (pinned1ec6 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1ec8 p.wide) 0x2060 0x1ece 4
    (pinned1ec8 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,dword,out,boolWord_eq] at pt
  exact ⟨t,by cases v <;> exact pt,gt.trans ga⟩

theorem valueTestCert {v : Bool} (p : At s 0x2058) (out : gpr s 0 = boolWord v) :
    ∃ t, ProtectedPath s t (if v then 0x2060 else 0x2161) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op2058 p.wide) 0x205a (pinned2058 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op205a p.wide) 0x2161 0x2060 4
    (pinned205a p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,dword,out,boolWord_eq] at pt
  exact ⟨t,by cases v <;> exact pt,gt.trans ga⟩

theorem checkJsonCert (q : FrameAt s 0x1ed3) (a : Pending s n h) :
    ∃ t, LocalPath s t (if h.json then 0x2161 else 0x1edd) 0 ∧ Kept s t := by
  have p := q.point.here
  obtain ⟨b,pb,gb,e⟩ := (ProtectedPath.start p).plain (op := op1ed3 p.wide) 0x1ed7
    (pinned1ed3 p.wide) ⟨p.ip,q.read 48 4⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op1ed7 p.wide) 0x2161 0x1edd 5
    (pinned1ed7 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (slot32 s 48) 0 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,a.slots.json,testFlag,Bool.not_not] at pt
  exact ⟨t,.sameRegs q pt (gt.trans gb),fun j _ => congrFun (gt.trans gb) j⟩

theorem checkIdentityCert (q : FrameAt s 0x2038) (a : Pending s n h) :
    ∃ t, LocalPath s t (if h.identity then 0x2161 else 0x2042) 0 ∧ Kept s t := by
  have p := q.point.here
  obtain ⟨b,pb,gb,e⟩ := (ProtectedPath.start p).plain (op := op2038 p.wide) 0x203c
    (pinned2038 p.wide) ⟨p.ip,q.read 72 4⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op203c p.wide) 0x2161 0x2042 5
    (pinned203c p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (slot32 s 72) 0 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,a.slots.identity,testFlag,Bool.not_not] at pt
  exact ⟨t,.sameRegs q pt (gt.trans gb),fun j _ => congrFun (gt.trans gb) j⟩

theorem checkCountedCert (q : FrameAt s 0x1f6f) (a : Pending s n h) :
    ∃ t, LocalPath s t (if h.framing.isSome then 0x2161 else 0x1f7b) 0 ∧ Kept s t := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op1f6f p.wide) 0x1f72 0 ((slot32 s 52).setWidth 64)
    (pinned1f6f p.wide) ⟨p.ip,q.read 52 4⟩ rfl rfl
  have r : LocalPath s b 0x1f72 0 :=
    .path q pb (by change gpr b 4 = _; rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,pc,gc,e⟩ := ProtectedPath.editEffect (op := op1f72 p.wide) pb 0x1f75 0
    ((dword b 0 ||| slot32 b 44).setWidth 64)
    (pinned1f72 p.wide) ⟨pb.ip,r.here.read 44 4⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := op1f75 p.wide) 0x2161 0x1f7b 5
    (pinned1f75 p.wide) pc.ip rfl rfl
  have z : (CoreTransfer.status c).ZF = ((dword b 0 ||| slot32 b 44) == 0) := e.flags.2.2.2.1
  have v : dword b 0 = countedFlag h.framing := by rw [dword,gb,a.slots.counted]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_5,z,v,(r.slot q 44).1,a.slots.chunked,testMode,Bool.not_not] at pt
  have kept : Keep s t [0] := by
    intro j off
    rw [gt,gc,gb]; simp at off; simp [setReg,off]
  exact ⟨t,.path q pt (kept 4 (by decide)) (kept 5 (by decide)),
    fun j m => kept j ((show ∀ j ∈ preserved, j ∉ ([0] : List Reg) by decide) j m)⟩

theorem checkChunkedCert (q : FrameAt s 0x1fbc) (a : Pending s n h) :
    ∃ t, LocalPath s t (if h.framing.isSome then 0x2161 else 0x1fc8) 0 ∧ Kept s t := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op1fbc p.wide) 0x1fbf 0 ((slot32 s 52).setWidth 64)
    (pinned1fbc p.wide) ⟨p.ip,q.read 52 4⟩ rfl rfl
  have r : LocalPath s b 0x1fbf 0 :=
    .path q pb (by change gpr b 4 = _; rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,pc,gc,e⟩ := ProtectedPath.editEffect (op := op1fbf p.wide) pb 0x1fc2 0
    ((dword b 0 ||| slot32 b 44).setWidth 64)
    (pinned1fbf p.wide) ⟨pb.ip,r.here.read 44 4⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := op1fc2 p.wide) 0x2161 0x1fc8 5
    (pinned1fc2 p.wide) pc.ip rfl rfl
  have z : (CoreTransfer.status c).ZF = ((dword b 0 ||| slot32 b 44) == 0) := e.flags.2.2.2.1
  have v : dword b 0 = countedFlag h.framing := by rw [dword,gb,a.slots.counted]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_5,z,v,(r.slot q 44).1,a.slots.chunked,testMode,Bool.not_not] at pt
  have kept : Keep s t [0] := by
    intro j off
    rw [gt,gc,gb]; simp at off; simp [setReg,off]
  exact ⟨t,.path q pt (kept 4 (by decide)) (kept 5 (by decide)),
    fun j m => kept j ((show ∀ j ∈ preserved, j ∉ ([0] : List Reg) by decide) j m)⟩

theorem valueDecisionCert (q : FrameAt s 0x2058) (a : Pending s n h)
    (out : gpr s 0 = boolWord b) : HandledCert s n (if b then some h else none) := by
  obtain ⟨t,p,g⟩ := valueTestCert q.point.here out
  cases b with
  | true => exact .pass (.sameRegs q p g) (a.sameRegs q p.forget g)
  | false => exact .reject (.sameRegs q p g)

theorem identityHandlerCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x2038) (a : ReadyField s n h name value) :
    HandledCert s n (if h.identity || !equal value (literal "identity") then none
      else some { h with identity := true }) := by
  obtain ⟨b,pb,kb⟩ := checkIdentityCert q a.pending
  cases old : h.identity with
  | true =>
    rw [old] at pb
    exact .reject pb
  | false =>
    rw [old] at pb
    have pre : LocalPath s b 0x2042 0 := pb
    have data := a.localStep q pre.toLocal kb
    obtain ⟨c,pc,kc,out⟩ := identityCallCert eqWalk pre.here data.text.value data.text.valueBelow
    have st := data.pending.path pre.here pc.toLocal kc
    have p := pc.here.point.here
    obtain ⟨d,w⟩ := writeCell pc.here (op := op2051 p.wide) 0x2058 72 (1#32)
      (pinned2051 p.wide) ⟨p.ip,pc.here.write 72 4⟩ rfl rfl
    have next : Pending d n { h with identity := true } :=
      ⟨Pending.putIdentity pc.here st.slots w.put,(w.put.other pc.here 68 32).trans st.index,
        st.ptr.move (fun j _ => congrFun w.put.regs j),st.valid⟩
    have end_ := valueDecisionCert w.run.here next (by rw [w.put.regs]; exact out :
      gpr d 0 = boolWord (equal value (literal "identity")))
    have full := ((end_.before w.run).before pc).before pre
    cases test : equal value (literal "identity") <;> rw [test] at full <;> exact full

theorem forbiddenFromCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x1e89) (a : Pending s n h)
    (src : CStringAt s (gpr s 14) name) (fit : (gpr s 14).toNat + name.length + 1 ≤ globalEnd) :
    HandledCert s n (if equal name (literal "trailer") || equal name (literal "upgrade") ||
      equal name (literal "location") then none else some h) := by
  obtain ⟨b,pb,kb,eb⟩ := trailerCallCert eqWalk q src fit
  obtain ⟨c,pc,gc⟩ := trailerTestCert pb.here.point.here eb
  have lc := pb.then (.sameRegs pb.here pc gc)
  cases tr : equal name (literal "trailer") with
  | true => rw [tr] at lc; exact .reject lc
  | false =>
    rw [tr] at lc
    have start : LocalPath s c 0x1ea0 0 := lc
    have kc : Kept s c := fun j m => (congrFun gc j).trans (kb j m)
    have cs : CStringAt c (gpr c 14) name := by
      rw [kc 14 (by decide)]; exact lc.string src fit
    obtain ⟨d,pd,kd,ed⟩ := upgradeCallCert eqWalk start.here cs (by rw [kc 14 (by decide)]; exact fit)
    obtain ⟨e,pe,ge⟩ := upgradeTestCert pd.here.point.here ed
    have le := (start.then pd).then (.sameRegs pd.here pe ge)
    cases up : equal name (literal "upgrade") with
    | true => rw [up] at le; exact .reject le
    | false =>
      rw [up] at le
      have last : LocalPath s e 0x1eb7 0 := le
      have ke : Kept s e := thenKept kc (fun j m => (congrFun ge j).trans (kd j m))
      have es : CStringAt e (gpr e 14) name := by
        rw [ke 14 (by decide)]; exact le.string src fit
      obtain ⟨v,pv,kv,ev⟩ := locationCallCert eqWalk last.here es (by rw [ke 14 (by decide)]; exact fit)
      obtain ⟨t,pt,gt⟩ := locationTestCert pv.here.point.here ev
      have lt := (last.then pv).then (.sameRegs pv.here pt gt)
      cases loc : equal name (literal "location") with
      | true =>
        rw [loc] at lt
        have p : At t 0x1ece := lt.here.point.here
        obtain ⟨u,pu,gu,_⟩ := (ProtectedPath.start p).plain (op := op1ece p.wide) 0x2161
          (pinned1ece p.wide) p.ip rfl rfl
        exact .reject (lt.then (.sameRegs lt.here pu gu))
      | false =>
        rw [loc] at lt
        have kt := thenKept ke (thenKept kv (show Kept v t from fun j _ => congrFun gt j))
        exact .pass lt (a.path q lt.toLocal kt)

theorem otherHandlerCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x1e82) (a : ReadyField s n h name value) :
    HandledCert s n (if equal name (literal "trailer") || equal name (literal "upgrade") ||
      equal name (literal "location") then none else some h) := by
  have p := q.point.here
  obtain ⟨t,pt,gt⟩ := (ProtectedPath.start p).edit (op := op1e82 p.wide) 0x1e89 14 lineBuf
    (pinned1e82 p.wide) p.ip rfl rfl
  have start : LocalPath s t 0x1e89 0 :=
    .path q pt (by change gpr t 4 = _; rw [gt]; rfl) (by rw [gt]; rfl)
  have ptr : Pointers t := ⟨by rw [gt]; exact a.pending.ptr.first,by rw [gt]; exact a.pending.ptr.second⟩
  have data := a.pending.move q start.ch (Nat.le_refl _) start.bp ptr
  have src : CStringAt t (gpr t 14) name := by
    rw [gt]; exact Ulib.cMove a.text.nameData pt.mem
  exact (forbiddenFromCert eqWalk start.here data src (by rw [gt]; exact a.text.nameBelow)).before start

theorem readyPath (a : ReadyField s n h name v) (q : FrameAt s i)
    (p : ProtectedPath s t j) {mask : List Reg} (k : Keep s t mask)
    (ok : ∀ r ∈ ([3,4,5,12,13,15] : List Reg), r ∉ mask := by decide) :
    LocalPath s t j 0 ∧ ReadyField t n h name v := by
  have step : LocalPath s t j 0 := .path q p (k 4 (ok 4 (by decide))) (k 5 (ok 5 (by decide)))
  have ptr : Pointers t :=
    ⟨(k 15 (ok 15 (by decide))).trans a.pending.ptr.first,
      (k 3 (ok 3 (by decide))).trans a.pending.ptr.second⟩
  exact ⟨step,⟨a.pending.move q step.ch (Nat.le_refl _) step.bp ptr,
    by rw [k 12 (ok 12 (by decide))]; exact a.text.same p.mem,
    by rw [k 13 (ok 13 (by decide)),k 12 (ok 12 (by decide)),a.prev]⟩⟩

theorem jsonInputsCert (q : FrameAt s 0x1edd) (a : ReadyField s n h name v) :
    ∃ t, LocalPath s t (if equal v (literal "application/json") ||
        equal v (literal "application/json; charset=utf-8") then 0x202f else 0x1f54) 0 ∧
      ReadyField t n h name v := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op1edd p.wide) 0x1ee1 0
    (mergeGPR 8 (memLoad s.external (gpr s 12 + 0) 8) (gpr s 0))
    (pinned1edd p.wide) ⟨p.ip,(cByte a.text.value).1⟩ rfl rfl
  have kb : Keep s b [0] := by intro r off; rw [gb]; simp at off; simp [setReg,off]
  obtain ⟨start,data⟩ := readyPath a q pb kb
  have byte : octet b 0 = (v.headD 0).toBitVec := by
    rw [octet,gb,(cByte a.text.value).2]; exact narrow _ _
  have first : CStringAt b (gpr b 15) (literal "application/json") := by
    rw [data.pending.ptr.first]; exact start.here.ro.string ref2742a (by decide)
  obtain ⟨c,r⟩ := FieldCmp.JsonPlain.run pb.toAt byte data.prev data.text.value first
  obtain ⟨d,pd,kd⟩ := FieldCmp.finish (yes := 0x202f) (fun p str => FieldCmp.JsonPlain.endTest p str) r
  obtain ⟨next,a'⟩ := readyPath data start.here pd kd
  cases eq : equal v (literal "application/json") with
  | true =>
    rw [eq] at next
    exact ⟨d,start.then next,a'⟩
  | false =>
    rw [eq] at next
    have al : octet d 0 = (v.headD 0).toBitVec := by rw [octet,kd 0 (by decide)]; exact byte
    have second : CStringAt d (gpr d 3) (literal "application/json; charset=utf-8") := by
      rw [a'.pending.ptr.second]; exact next.here.ro.string ref272f4 (by decide)
    obtain ⟨e,w⟩ := FieldCmp.JsonSpaced.run next.here.point.here al a'.prev a'.text.value second
    obtain ⟨t,pt,kt⟩ := FieldCmp.finish (yes := 0x202f) (fun p str => FieldCmp.JsonSpaced.endTest p str) w
    obtain ⟨last,ret⟩ := readyPath a' next.here pt kt
    exact ⟨t,(start.then next).then last,ret⟩

theorem compactHandlerCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x1f54) (a : ReadyField s n h name v) :
    HandledCert s n (if equal v (literal "application/json;charset=utf-8")
      then some {h with json := true} else none) := by
  obtain ⟨b,pb,kb,out⟩ := compactCallCert eqWalk q a.text.value a.text.valueBelow
  have data := a.pending.path q pb.toLocal kb
  have p := pb.here.point.here
  obtain ⟨c,w⟩ := writeCell pb.here (op := op1f63 p.wide) 0x1f6a 48 (1#32)
    (pinned1f63 p.wide) ⟨p.ip,pb.here.write 48 4⟩ rfl rfl
  have next : Pending c n { h with json := true } :=
    ⟨Pending.putJson pb.here data.slots w.put,(w.put.other pb.here 68 32).trans data.index,
      data.ptr.move (fun j _ => congrFun w.put.regs j),data.valid⟩
  have z := w.run.here.point.here
  obtain ⟨t,pt,gt,_⟩ := (ProtectedPath.start z).plain (op := op1f6a z.wide) 0x2058
    (pinned1f6a z.wide) z.ip rfl rfl
  have value : gpr t 0 = boolWord (equal v (literal "application/json;charset=utf-8")) :=
    by rw [gt,w.put.regs,out]
  have step := LocalPath.sameRegs w.run.here pt gt
  have r := valueDecisionCert step.here (next.sameRegs w.run.here pt.forget gt) value
  exact ((r.before step).before w.run).before pb

theorem markJsonCert (q : FrameAt s 0x202f) (a : Pending s n h) :
    HandledCert s n (some { h with json := true }) := by
  have p := q.point.here
  obtain ⟨b,w⟩ := writeCell q (op := op202f p.wide) 0x2036 48 (1#32)
    (pinned202f p.wide) ⟨p.ip,q.write 48 4⟩ rfl rfl
  have next : Pending b n { h with json := true } :=
    ⟨Pending.putJson q a.slots w.put,(w.put.other q 68 32).trans a.index,
      a.ptr.move (fun j _ => congrFun w.put.regs j),a.valid⟩
  have z := w.run.here.point.here
  obtain ⟨t,pt,gt,_⟩ := (ProtectedPath.start z).plain (op := op2036 z.wide) 0x2060
    (pinned2036 z.wide) z.ip rfl rfl
  exact .pass (w.run.later pt (congrFun gt 4) (congrFun gt 5)) (next.sameRegs w.run.here pt.forget gt)

theorem mediaHandlerCert (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x1ed3) (a : ReadyField s n h name v) :
    HandledCert s n (if h.json || !jsonType v then none else some { h with json := true }) := by
  obtain ⟨b,pb,kb⟩ := checkJsonCert q a.pending
  cases old : h.json with
  | true =>
    rw [old] at pb
    exact .reject pb
  | false =>
    rw [old] at pb
    have start : LocalPath s b 0x1edd 0 := pb
    obtain ⟨c,pc,data⟩ := jsonInputsCert start.here (a.localStep q start.toLocal kb)
    unfold jsonType
    cases eq : equal v (literal "application/json") ||
        equal v (literal "application/json; charset=utf-8") with
    | true =>
      rw [eq] at pc
      exact (markJsonCert pc.here data.pending).before (start.then pc)
    | false =>
      rw [eq] at pc
      have result := (compactHandlerCert eqWalk pc.here data).before (start.then pc)
      cases test : equal v (literal "application/json;charset=utf-8") <;>
        rw [test] at result <;> exact result

theorem finalChunkedTestCert (p : At s 0x201f) (str : CStringAt s (gpr s 0) rest) :
    ∃ t, ProtectedPath s t (if equal [] rest then 0x2060 else 0x202a) ∧
      gpr t = setReg (gpr s) 13 0 := by
  obtain ⟨b,pb,gb,eb⟩ := (ProtectedPath.start p).plain (op := op201f p.wide) 0x2022
    (pinned201f p.wide) ⟨p.ip,(cByte str).1⟩ rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := ProtectedPath.editEffect (op := op2022 p.wide) pb 0x2028 13 0
    (pinned2022 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := op2028 p.wide) 0x2060 0x202a 4
    (pinned2028 p.wide) pc.ip rfl rfl
  have fb : CoreTransfer.status b = cmpSpec (memLoad s.external (gpr s 0+0) 8) 0 :=
    sameFlags eb.flags
  have fc : CoreTransfer.status c = CoreTransfer.status b :=
    ec.agrees.agree .flags (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
  rw [CoreTransfer.cond,condHolds_4,fc,fb,cmpSpec_ZF,(cByte str).2,byteEq] at pt
  simp only [decide_eq_true_eq,Http.Cpu.Inline.nilTest str] at pt
  exact ⟨t,pt,by rw [gt,gc,gb]⟩

theorem installChunkedCert (q : FrameAt s 0x2011) (a : Pending s n h)
    (free : h.framing = none) (str : CStringAt s (gpr s 0) rest)
    (bound : (gpr s 0).toNat + rest.length < Secure.globalEnd) :
    HandledCert s n (if equal [] rest then some {h with framing := some .chunked} else none) := by
  have p := q.point.here
  obtain ⟨b,wb⟩ := writeCell q (op := op2011 p.wide) 0x2018 44 (1#32)
    (pinned2011 p.wide) ⟨p.ip,q.write 44 4⟩ rfl rfl
  obtain ⟨c,wc⟩ := writeCell wb.run.here (op := op2018 p.wide) 0x201f 52 (0#32)
    (pinned2018 p.wide) ⟨wb.run.here.point.rip,wb.run.here.write 52 4⟩ rfl rfl
  have start := wb.run.then (wc.run.widen 56)
  have src : CStringAt c (gpr c 0) rest := by
    rw [wc.put.regs,wb.put.regs]; exact start.string str bound
  obtain ⟨t,pt,gt⟩ := finalChunkedTestCert start.here.point.here src
  have last := start.later pt (by change gpr t 4 = _; rw [gt]; rfl) (by rw [gt]; rfl)
  cases ok : equal [] rest with
  | false =>
    rw [ok] at last
    have z : At t 0x202a := last.here.point.here
    obtain ⟨u,pu,gu,_⟩ := (ProtectedPath.start z).plain (op := op202a z.wide) 0x2164
      (pinned202a z.wide) z.ip rfl rfl
    exact .failure (last.later pu (congrFun gu 4) (congrFun gu 5)) (by rw [gu,gt]; rfl)
  | true =>
    rw [ok] at last
    have slots := Pending.putCounted wb.run.here (Pending.putChunked q a.slots wb.put) wc.put
    rw [free] at slots
    have idx := (wc.put.other wb.run.here 68 32).trans ((wb.put.other q 68 32).trans a.index)
    have data : Pending c n {h with framing := some .chunked} :=
      ⟨slots,idx,a.ptr.move (fun j _ => by rw [wc.put.regs,wb.put.regs]),by intro n no; cases no⟩
    have ptr : Pointers t := ⟨by rw [gt]; exact data.ptr.first,by rw [gt]; exact data.ptr.second⟩
    exact .pass last (data.move start.here (.still (hi := 0) (lo := 0) pt.mem) (Nat.zero_le _)
      (by rw [gt]; rfl) ptr)

theorem chunkedHandlerCert (q : FrameAt s 0x1fbc) (a : ReadyField s n h name v) :
    HandledCert s n (if h.framing.isSome || !equal v (literal "chunked") then none
      else some {h with framing := some .chunked}) := by
  obtain ⟨b,pb,kb⟩ := checkChunkedCert q a.pending
  cases old : h.framing with
  | some mode =>
    rw [old] at pb
    exact .reject pb
  | none =>
    rw [old] at pb
    have pre : LocalPath s b 0x1fc8 0 := pb
    have data := a.localStep q pre.toLocal kb
    have p := pre.here.point.here
    obtain ⟨c,pc,gc⟩ := (ProtectedPath.start p).edit (op := op1fc8 p.wide) 0x1fcc 1
      (mergeGPR 8 (memLoad b.external (gpr b 12+0) 8) (gpr b 1))
      (pinned1fc8 p.wide) ⟨p.ip,(cByte data.text.value).1⟩ rfl rfl
    have kc : Keep b c [1] := by intro j off; rw [gc]; simp at off; simp [setReg,off]
    obtain ⟨step,a'⟩ := readyPath data pre.here pc kc
    have byte : octet c 1 = (v.headD 0).toBitVec := by
      rw [octet,gc,(cByte data.text.value).2]; exact narrow _ _
    obtain ⟨t,r⟩ := FieldCmp.Chunked.run pc.toAt byte a'.prev a'.text.value
      (step.here.ro.string ref27225 (by decide))
    rcases r.2 with ⟨run,ne⟩|⟨run,rest,str,eq,bound⟩
    · rw [ne]
      exact .reject ((pre.then step).then (readyPath a' step.here run r.1).1)
    obtain ⟨last,data'⟩ := readyPath a' step.here run r.1
    have done := installChunkedCert last.here data'.pending old str
      (bound.resolve_left (by decide))
    have full := done.before ((pre.then step).then last)
    rw [eq]
    cases ok : equal [] rest <;> rw [ok] at full <;> exact full

variable {ans : Option Nat}

theorem sizeTestCert (p : At s 0x1f93) (out : dword s 0 = passedSize ans) :
    ∃ t, ProtectedPath s t (if ans.isSome then 0x1f9b else 0x2161) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op1f93 p.wide) 0x1f95
    (pinned1f93 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1f95 p.wide) 0x2161 0x1f9b 4
    (pinned1f95 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,out] at pt
  exact ⟨t,by cases ans <;> exact pt,gt.trans ga⟩

theorem sizeResetCert (q : FrameAt s 0x1f8c) (a : Pending s n h)
    (free : h.framing = none) (out : dword s 0 = passedSize ans) :
    ∃ t, LocalPath s t (if ans.isSome then 0x1f9b else 0x2161) 56 ∧
      Pending t n h ∧ slot32 t 76 = slot32 s 76 := by
  have p := q.point.here
  obtain ⟨b,w⟩ := writeCell q (op := op1f8c p.wide) 0x1f93 44 (0#32)
    (pinned1f8c p.wide) ⟨p.ip,q.write 44 4⟩ rfl rfl
  have flags : FieldSlots b h := by
    have slots := Pending.putChunked q a.slots w.put
    unfold FieldSlots
    rw [free] at slots ⊢
    exact slots
  have st : Pending b n h :=
    ⟨flags,(w.put.other q 68 32).trans a.index,a.ptr.move (fun j _ => congrFun w.put.regs j),a.valid⟩
  obtain ⟨t,pt,gt⟩ := sizeTestCert (ans := ans) w.run.here.point.here
    (by rw [dword,w.put.regs]; exact out)
  have last := LocalPath.sameRegs w.run.here pt gt
  exact ⟨t,w.run.then (last.widen 56),st.sameRegs w.run.here pt.forget gt,
    (last.slot w.run.here 76).1.trans (w.put.other q 76 32)⟩

theorem measureContentLengthCert (measure : HighLines.SizeWalk) (q : FrameAt s 0x1f7b) (a : ReadyField s n h name v)
    (free : h.framing = none) :
    ∃ t, LocalPath s t (if (sizeOfField v 10).isSome then 0x1f9b else 0x2161) 56 ∧ Pending t n h ∧
      ∀ len, sizeOfField v 10 = some len → (slot32 t 76).toNat = len ∧ len ≤ bodyMax := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op1f7b p.wide) 0x1f7e 7 (gpr s 12)
    (pinned1f7b p.wide) p.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1f7e p.wide) 0x1f83 6 10
    (pinned1f7e p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1f83 p.wide) 0x1f87 2 (slotAddr c 76)
    (pinned1f83 p.wide) pc.ip rfl rfl
  have kd : Keep s d [2,6,7] := by
    intro r off; rw [gd,gc,gb]; simp at off; simp [setReg,off]
  obtain ⟨start,data⟩ := readyPath a q pd kd
  have src : gpr d 7 = gpr d 12 := by rw [gd,gc,gb]; rfl
  have radix : (dword d 6).toNat = 10 := by rw [dword,gd,gc]; rfl
  obtain ⟨e,push⟩ := pd.toAt.call start.here.point.bank.room 0x229e 0x1f8c 0x312
    (pinned1f87 p.wide) rfl rfl (by decide)
  have cert := CertStep.ofStep pd.toAt (op1f87 p.wide) ⟨pd.ip,start.here.point.bank.room⟩
    (pinned1f87 p.wide) (by decide) (by rw [push.rip]; decide) push.step
  obtain ⟨w,m⟩ := sizeFromCert (xs := v) measure start.here push cert (by decide) (by decide)
    (by rw [src]; exact data.text.value) (by rw [src]; exact data.text.valueBelow)
    (by rw [radix]; decide) 76 (by rw [slotAddr,gd]; rfl)
  rw [radix] at m
  obtain ⟨t,pt,a',cell⟩ := sizeResetCert m.run.here (m.pending start.here data.pending) free m.result
  exact ⟨t,((start.widen 56).then (m.run.widen 56)).then pt,a',
    fun len ok => by rw [cell]; exact m.size len ok⟩

theorem lengthNonzeroCert (p : At s 0x1faf) (val : (dword s 0).toNat = len) :
    ∃ t, ProtectedPath s t (if len = 0 then 0x1fb7 else 0x2060) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start p).plain (op := op1faf p.wide) 0x1fb1
    (pinned1faf p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1fb1 p.wide) 0x2060 0x1fb7 5
    (pinned1fb1 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  have eq : (dword s 0 == 0) = decide (len = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,val]; rfl
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self,eq] at pt
  have site : (if !decide (len = 0) then 0x2060 else 0x1fb7 : Nat) =
      (if len = 0 then 0x1fb7 else 0x2060) := by simp
  rw [site] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem installCountedCert (q : FrameAt s 0x1f9b) (a : Pending s n h) (free : h.framing = none)
    (value : (slot32 s 76).toNat = len) (small : len ≤ bodyMax) :
    HandledCert s n (if len = 0 then none else some {h with framing := some (.counted len)}) := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op1f9b p.wide) 0x1f9e 0
    ((slot32 s 76).setWidth 64) (pinned1f9b p.wide) ⟨p.ip,q.read 76 4⟩ rfl rfl
  have start : LocalPath s b 0x1f9e 0 :=
    .path q pb (by change gpr b 4 = _; rw [gb]; rfl) (by rw [gb]; rfl)
  have slots := a.slots.move q start.ch (Nat.le_refl _) start.bp
  obtain ⟨c,wc⟩ := writeCell start.here (op := op1f9e p.wide) 0x1fa5 52 (1#32)
    (pinned1f9e p.wide) ⟨pb.ip,start.here.write 52 4⟩ rfl rfl
  have st := Pending.putCounted start.here slots wc.put
  have pc := wc.run.here.point.here
  obtain ⟨d,pd,gd⟩ := (ProtectedPath.start pc).edit (op := op1fa5 p.wide) 0x1fab 13 0
    (pinned1fa5 p.wide) pc.ip rfl rfl
  have k : LocalPath c d 0x1fab 0 :=
    .path wc.run.here pd (by change gpr d 4 = _; rw [gd]; rfl) (by rw [gd]; rfl)
  have st' := st.move wc.run.here k.ch (Nat.le_refl _) k.bp
  obtain ⟨e,we⟩ := writeCell k.here (op := op1fab p.wide) 0x1faf 64 (gpr d 0)
    (pinned1fab p.wide) ⟨pd.ip,k.here.write 64 8⟩ rfl rfl
  have before := (((start.widen 48).then wc.run).then (k.widen 48)).then (we.run.widen 48)
  have reg : gpr d 0 = (slot32 s 76).setWidth 64 := by rw [gd,wc.put.regs,gb]; rfl
  have out : (dword e 0).toNat = len := by rw [dword,we.put.regs,reg,Http.Cpu.low32,value]
  obtain ⟨t,pt,gt⟩ := lengthNonzeroCert we.run.here.point.here out
  have path := before.later pt (congrFun gt 4) (congrFun gt 5)
  by_cases bad : len = 0
  · rw [ite_eq_left bad] at path ⊢
    have z := path.here.point.here
    obtain ⟨u,pu,gu,_⟩ := (ProtectedPath.start z).plain (op := op1fb7 z.wide) 0x2164
      (pinned1fb7 z.wide) z.ip rfl rfl
    exact .failure (path.later pu (congrFun gu 4) (congrFun gu 5))
      (by rw [gu,gt,we.put.regs,gd]; rfl)
  rw [ite_eq_right bad] at path ⊢
  have flags := Pending.putLength k.here st' we.put
  have number : gpr d 0 = BitVec.ofNat 64 len := by
    rw [reg,← value,BitVec.ofNat_toNat]
  rw [number,free] at flags
  have idx := (we.put.other k.here 68 32).trans ((k.slot wc.run.here 68).1.trans
    ((wc.put.other start.here 68 32).trans ((start.slot q 68).1.trans a.index)))
  have ptr : Pointers e := ⟨by rw [we.put.regs,gd,wc.put.regs,gb]; exact a.ptr.first,
    by rw [we.put.regs,gd,wc.put.regs,gb]; exact a.ptr.second⟩
  have valid : ValidFields {h with framing := some (.counted len)} := by
    intro m eq
    change some (Mode.counted len) = some (Mode.counted m) at eq
    cases eq
    exact ⟨Nat.pos_of_ne_zero bad,small⟩
  have result : Pending e n {h with framing := some (.counted len)} := ⟨flags,idx,ptr,valid⟩
  exact .pass path (result.sameRegs we.run.here pt.forget gt)

theorem countedHandlerCert (measure : HighLines.SizeWalk) (q : FrameAt s 0x1f6f) (a : ReadyField s n h name v) :
    HandledCert s n (if h.framing.isSome then none else
      match sizeOfField v 10 with
      | some (m+1) => some {h with framing := some (.counted (m+1))}
      | _ => none) := by
  obtain ⟨b,pb,kb⟩ := checkCountedCert q a.pending
  cases old : h.framing with
  | some m =>
    rw [old] at pb
    exact .reject pb
  | none =>
    rw [old] at pb
    have start : LocalPath s b 0x1f7b 0 := pb
    obtain ⟨c,pc,data,cell⟩ := measureContentLengthCert measure start.here (a.localStep q start.toLocal kb) old
    have path := (start.widen 56).then pc
    cases ans : sizeOfField v 10 with
    | none =>
      rw [ans] at path
      exact .reject path
    | some m =>
      rw [ans] at path
      have val := cell m ans
      have step := (installCountedCert path.here data old val.1 val.2).before path
      cases m <;> exact step

theorem fieldMachineCert (measure : HighLines.SizeWalk) (eqWalk : HighLines.EqualWalk) (q : FrameAt s (fieldPC name)) (a : ReadyField s n h name v) :
    HandledCert s n (field h name v) := by
  unfold fieldPC at q
  unfold field
  split at q
  · rename_i ok; rw [ite_eq_left ok]; exact mediaHandlerCert eqWalk q a
  rename_i noType
  rw [ite_eq_right noType]
  split at q
  · rename_i ok; rw [ite_eq_left ok]; exact countedHandlerCert measure q a
  rename_i noLength
  rw [ite_eq_right noLength]
  split at q
  · rename_i ok; rw [ite_eq_left ok]; exact chunkedHandlerCert q a
  rename_i noTransfer
  rw [ite_eq_right noTransfer]
  split at q
  · rename_i ok; rw [ite_eq_left ok]; exact identityHandlerCert eqWalk q a
  rename_i noEncoding
  rw [ite_eq_right noEncoding]
  exact otherHandlerCert eqWalk q a

theorem nonblankCert (measure : HighLines.SizeWalk) (eqWalk : HighLines.EqualWalk) (q : FrameAt s 0x1c76) (a : HeaderTop s n h) (line : LineData s xs ys k) :
    ∃ t, (Resolution env s t [] [] ∧ nextFields h xs = none) ∨
      (∃ h', Fragment env s t 0x2060 [] ∧ Pending t n h' ∧ nextFields h xs = some h' ∧
        ReadAhead t ys ∧ metaCount t = k) := by
  obtain ⟨u,result⟩ := prepareFieldCert (env := env) q a line
  rcases result with ⟨p,ne⟩|⟨name,v,r⟩
  · obtain ⟨t,fail⟩ := p.reject
    exact ⟨t,.inl ⟨fail,by rw [nextFields,ne]; rfl⟩⟩
  have run := fieldMachineCert measure eqWalk r.step.here r.ready
  have eq : nextFields h xs = field h name v := by rw [nextFields,r.split]; rfl
  cases ans : field h name v with
  | none =>
    rw [ans] at run
    obtain ⟨t,p,zero⟩ := run
    exact ⟨t,.inl ⟨(r.step.after p.step).fail zero,eq.trans ans⟩⟩
  | some h' =>
    rw [ans] at run
    obtain ⟨t,p,post⟩ := run
    exact ⟨t,.inr ⟨h',r.step.after p.step,post,eq.trans ans,p.ahead r.ahead,
      p.count.trans r.count⟩⟩

theorem fieldWalk (eqWalk : HighLines.EqualWalk) (measure : HighLines.SizeWalk) : FieldWalk := by
  intro env s n k h xs ys q top line
  exact nonblankCert measure eqWalk q top line

theorem parser (eqWalk : HighLines.EqualWalk) (measure : HighLines.SizeWalk) :
    Parser (zone := SiteScope.all) :=
  parserOfParts statusWalk (fieldWalk eqWalk measure) countedWalk (chunkedWalk measure)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
