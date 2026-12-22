import Harness.Proofs.HighHttpSearch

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
open ToolsArgs (CStringAt)

variable {s t u : Slot.CPU} {x : UInt8} {xs ys : Bytes} {i j k n : Nat}

private def belowA (x : UInt8) := decide ((sx (lower x)).toInt < (97 : BitVec 32).toInt)
private def decByte (x : UInt8) :=
  ((((sx x).setWidth 64 + (-48#64)).setWidth 32).setWidth 64).setWidth 8

private theorem belowDigit : ∀ x : UInt8, belowA x = true →
    decide ((decByte x).toNat < (10 : BitVec 8).toNat) = nameAlpha x := by decide

private theorem aboveDigit : ∀ x : UInt8, belowA x = false →
    decide ((decByte x).toNat < (10 : BitVec 8).toNat) = false ∧
    decide ((sx (lower x)).toNat < (123 : BitVec 32).toNat) = nameAlpha x := by decide

theorem nameLowerCert (p : At s 0x1cb4) (read : DataReadable s (nameAddr s) 1)
    (byte : memLoad s.external (nameAddr s) 8 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x1cc5 ∧ Keep s t [0,1,6] ∧
      gpr t 6 = (sx x).setWidth 64 ∧ dword t 0 = sx (lower x) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1cb4 p.wide) 0x1cb9 6
    (((memLoad s.external (nameAddr s) 8).signExtend 32).setWidth 64)
    (pinned1cb4 p.wide) ⟨p.ip,read⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1cb9 p.wide) 0x1cbc 1
    (((gpr a 6 + (-65#64)).setWidth 32).setWidth 64) (pinned1cb9 p.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1cbc p.wide) 0x1cbf 0
    (((gpr c 6 + 32).setWidth 32).setWidth 64) (pinned1cbc p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op1cbf p.wide) 0x1cc2
    (pinned1cbf p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op1cc2 p.wide) 0x1cc5 0
    ((if cond e 3 then dword e 6 else dword e 0).setWidth 64) (pinned1cc2 p.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 1) 26 := sameFlags flags.flags
  have aa : gpr a 6 = (sx x).setWidth 64 := by rw [ga,byte]; rfl
  have cc : gpr c 6 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 1 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact Http.Cpu.low32 _
  have esi : dword e 6 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 6).setWidth 32 = _
    rw [cc,Http.Cpu.low32]
  have eax : dword e 0 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact Http.Cpu.low32 _
  refine ⟨t,pt,?_,by rw [gt,ge,gd]; exact cc,?_⟩
  · intro j off
    rw [gt,ge,gd,gc,ga]
    simp at off
    simp [setReg,off]
  · rw [dword,gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,esi,eax]
    exact (Http.Cpu.low32 _).trans (lowerExact x)

private theorem nameBelow (p : At s 0x1cd9) (value : gpr s 6 = (sx x).setWidth 64)
    (lt : belowA x = true) : ∃ t, ProtectedPath s t (if nameAlpha x then 0x1cfc else 0x1ce0) ∧
      Keep s t [0,1] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1cd9 p.wide) 0x1cdc 0
    (((gpr s 6 + (-48#64)).setWidth 32).setWidth 64) (pinned1cd9 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1cdc p.wide) 0x1cde (pinned1cdc p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op1cde p.wide) 0x1cfc 0x1ce0 2
    (pinned1cde p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (octet a 0) 10 := sameFlags e.flags
  have al : octet a 0 = decByte x := by rw [octet,ga,value]; rfl
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF,al,belowDigit x lt] at pt
  refine ⟨t,pt,?_⟩
  intro j ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  rw [gt,gb,ga,setReg,ite_eq_right ne.1]

private theorem nameAbove (p : At s 0x1cca) (value : gpr s 6 = (sx x).setWidth 64)
    (fold : dword s 0 = sx (lower x)) (ge : belowA x = false) :
    ∃ t, ProtectedPath s t (if nameAlpha x then 0x1cfc else 0x1ce0) ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1cca p.wide) 0x1ccd 1
    (((gpr s 6 + (-48#64)).setWidth 32).setWidth 64) (pinned1cca p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1ccd p.wide) 0x1cd0 (pinned1ccd p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1cd0 p.wide) 0x1cfc 0x1cd2 2
    (pinned1cd0 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (octet a 1) 10 := sameFlags e.flags
  have cl : octet a 1 = decByte x := by rw [octet,ga,value]; rfl
  obtain ⟨no,check⟩ := aboveDigit x ge
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF,cl,no] at pc
  change ProtectedPath s c 0x1cd2 at pc
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := op1cd2 p.wide) 0x1cd5 (pinned1cd2 p.wide) pc.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pd.branch (op := op1cd5 p.wide) 0x1ce0 0x1cd7 3
    (pinned1cd5 p.wide) pd.ip rfl rfl
  have flags : CoreTransfer.status d = cmpSpec (dword c 0) 123 := sameFlags ed.flags
  have eax : dword c 0 = sx (lower x) := by rw [dword,gc,gb,ga]; exact fold
  rw [CoreTransfer.cond,condHolds_3,flags,Refine.cmpSpec_CF,eax,check] at pu
  have keep : Keep s u [0,1] := by
    intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [gu,gd,gc,gb,ga,setReg,ite_eq_right ne.2]
  cases yes : nameAlpha x with
  | false => rw [yes] at pu; exact ⟨u,pu,keep⟩
  | true =>
    rw [yes] at pu
    change ProtectedPath s u 0x1cd7 at pu
    obtain ⟨t,pt,gt,_⟩ := pu.plain (op := op1cd7 p.wide) 0x1cfc (pinned1cd7 p.wide) pu.ip rfl rfl
    exact ⟨t,pt,by rw [Keep,gt]; exact keep⟩

theorem nameTestCert (p : At s 0x1cb4) (read : DataReadable s (nameAddr s) 1)
    (byte : memLoad s.external (nameAddr s) 8 = x.toBitVec) :
    ∃ t, ProtectedPath s t (if nameAlpha x then 0x1cfc else 0x1ce0) ∧
      Keep s t [0,1,6] ∧ octet t 6 = x.toBitVec := by
  obtain ⟨u,pu,ku,v,l⟩ := nameLowerCert p read byte
  obtain ⟨a,pa,ga,e⟩ := pu.plain (op := op1cc5 p.wide) 0x1cc8 (pinned1cc5 p.wide) pu.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op1cc8 p.wide) 0x1cd9 0x1cca 12
    (pinned1cc8 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (dword u 0) 97 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_12,f,Refine.cmpSpec_lt,l] at pb
  change ProtectedPath s b (if belowA x then 0x1cd9 else 0x1cca) at pb
  have value : gpr b 6 = (sx x).setWidth 64 := by rw [gb,ga,v]
  have fold : dword b 0 = sx (lower x) := by rw [dword,gb,ga]; exact l
  have run : ∃ t, ProtectedPath b t (if nameAlpha x then 0x1cfc else 0x1ce0) ∧ Keep b t [0,1] := by
    cases ok : belowA x with
    | false => rw [ok] at pb; exact nameAbove pb.toAt value fold ok
    | true => rw [ok] at pb; exact nameBelow pb.toAt value ok
  obtain ⟨t,pt,keep⟩ := run
  refine ⟨t,pb.join pt,?_,?_⟩
  · intro j ne
    rw [keep j (by simp at ne ⊢; exact ⟨ne.1,ne.2.1⟩),gb,ga,ku j ne]
  · rw [octet,keep 6 (by decide),value]
    exact (show ∀ y : UInt8, ((sx y).setWidth 64).setWidth 8 = y.toBitVec by decide) x

private theorem punctuationTest (p : FrameAt s 0x1ce0)
    (byte : octet s 6 = x.toBitVec) (nz : x ≠ 0) :
    ∃ t, LocalPath s t (if x ∈ punctuation then 0x1cfc else 0x2161) 0 ∧ Kept s t ∧
      gpr t 2 = lineBuf := by
  have h := p.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1ce0 h.wide) 0x1ce7 7 (pcAt 0x275ae)
    (pinned1ce0 h.wide) h.ip rfl rfl
  have step : LocalPath s a 0x1ce7 0 := .path p pa
    (by change gpr a 4 = _; rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨u,call⟩ := pa.toAt.call step.here.point.bank.room 0x13d 0x1cec 0xffffe451
    (pinned1ce7 h.wide) rfl rfl (by decide)
  have args : gpr a 7 = pcAt 0x275ae := by rw [ga]; rfl
  have str : CStringAt a (gpr a 7) punctuation := by
    rw [args]; exact step.here.ro.string ref275ae (by decide)
  have cert := CertStep.ofStep pa.toAt (op1ce7 h.wide) ⟨pa.ip,step.here.point.bank.room⟩
    (pinned1ce7 h.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨b,pb,keep,val⟩ := strchrFromCert step.here call cert (by decide) (by decide) str
    (by rw [args]; decide) (by rw [octet,ga]; exact byte) nz
  have hit : gpr b 0 = 0 ↔ x ∉ punctuation := by
    rw [val,args]
    exact (show ∀ c : UInt8, (if c ∈ punctuation then bump (pcAt 0x275ae)
      (punctuation.idxOf c) else 0) = 0 ↔ c ∉ punctuation by decide) x
  obtain ⟨c,pc,gc⟩ := (ProtectedPath.start pb.here.point.here).edit (op := op1cec h.wide) 0x1cf3 2 lineBuf
    (pinned1cec h.wide) pb.here.point.rip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1cf3 h.wide) 0x1cf6 (pinned1cf3 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1cf6 h.wide) 0x2161 0x1cfc 4
    (pinned1cf6 h.wide) pd.ip rfl rfl
  have z : (CoreTransfer.status d).ZF = ((gpr c 0 &&& gpr c 0) == 0) := e.flags.2.2.2.1
  have eax : gpr c 0 = gpr b 0 := by rw [gc]; rfl
  simp only [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,eax,beq_iff_eq,hit,ite_not] at pt
  refine ⟨t,(step.then pb).later pt (by change gpr t 4 = _; rw [gt,gd,gc]; rfl)
    (by rw [gt,gd,gc]; rfl),?_,by rw [gt,gd,gc]; rfl⟩
  intro j mem
  have off := (show ∀ j ∈ preserved, j ≠ 2 ∧ j ≠ 7 by decide) j mem
  rw [gt,gd,gc,setReg,ite_eq_right off.1,keep j mem,ga,setReg,ite_eq_right off.2]

theorem nameCharMachineCert (p : FrameAt s 0x1cb4) (base : gpr s 2 = lineBuf)
    (read : DataReadable s (nameAddr s) 1) (byte : memLoad s.external (nameAddr s) 8 = x.toBitVec)
    (nz : x ≠ 0) :
    ∃ t, LocalPath s t (if nameChar x then 0x1cfc else 0x2161) 0 ∧ Kept s t ∧ gpr t 2 = lineBuf := by
  obtain ⟨a,pa,keep,arg⟩ := nameTestCert p.point.here read byte
  have saved : Kept s a := fun j mem => keep j
    ((show ∀ j ∈ preserved, j ∉ ([0,1,6] : List Reg) by decide) j mem)
  have sp : stackPtr a = stackPtr s := keep 4 (by decide)
  have decision : nameChar x = (nameAlpha x || decide (x ∈ punctuation)) := by
    change (nameAlpha x || punctuation.contains x) = _
    rw [show punctuation.contains x = decide (x ∈ punctuation) by simp]
  rw [decision]
  cases eq : nameAlpha x with
  | true =>
    rw [eq] at pa
    exact ⟨a,.path p pa sp (saved 5 (by decide)),saved,(keep 2 (by decide)).trans base⟩
  | false =>
    rw [eq] at pa
    have step : LocalPath s a 0x1ce0 0 := .path p pa sp (saved 5 (by decide))
    obtain ⟨t,h,k,v⟩ := punctuationTest step.here arg nz
    simp only [Bool.false_or,decide_eq_true_eq]
    exact ⟨t,step.then h,thenKept saved k,v⟩

theorem stepNameCert (p : At s 0x1cfc) (index : gpr s 15 = BitVec.ofNat 64 i)
    (len : gpr s 13 = BitVec.ofNat 64 (i + (x::xs).length)) (bound : i + (x::xs).length < 8193) :
    ∃ t, ProtectedPath s t (if xs = [] then 0x1d04 else 0x1cb4) ∧
      gpr t = setReg (gpr s) 15 (BitVec.ofNat 64 (i+1)) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1cfc p.wide) 0x1cff 15
    (gpr s 15 + 1) (pinned1cfc p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1cff p.wide) 0x1d02 (pinned1cff p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op1d02 p.wide) 0x1cb4 0x1d04 5
    (pinned1d02 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (gpr a 13) (gpr a 15) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF] at pt
  have inc : gpr s 15 + 1 = BitVec.ofNat 64 (i+1) := by rw [index,BitVec.ofNat_add]; rfl
  rw [inc] at ga
  have count : gpr a 13 = BitVec.ofNat 64 (i+(x::xs).length) := by rw [ga]; exact len
  have cur : gpr a 15 = BitVec.ofNat 64 (i+1) := by rw [ga]; rfl
  have equal : (gpr a 13 == gpr a 15) = decide (xs = []) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,count,cur,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,← List.length_eq_zero_iff]
    rw [List.length_cons] at bound ⊢
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [equal] at pt
  have site : (if !decide (xs = []) then 0x1cb4 else 0x1d04 : Nat) =
      (if xs = [] then 0x1d04 else 0x1cb4) := by simp
  rw [site] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga)⟩

def NameScannedCert (s t : Slot.CPU) (xs : Bytes) :=
  LocalPath s t (if xs.all nameChar then 0x1d04 else 0x2161) 0 ∧
  ∀ r ∈ ([3,12,14] : List Reg), gpr t r = gpr s r

theorem nameLoopCert (p : NamePosition s i (x::xs)) :
    ∃ t, NameScannedCert s t (x::xs) := by
  induction xs generalizing s x i
  all_goals
    obtain ⟨read,byte,nz⟩ := p.byte
    obtain ⟨a,step,kept,base⟩ := nameCharMachineCert p.here p.base read byte nz
    unfold NameScannedCert
    rw [List.all_cons]
    cases ok : nameChar x with
    | false =>
      rw [ok] at step
      exact ⟨a,step,fun j mem => kept j
        ((show ∀ j ∈ ([3,12,14] : List Reg), j ∈ preserved by decide) j mem)⟩
    | true =>
      rw [ok] at step
      obtain ⟨b,path,regs⟩ := stepNameCert step.here.point.here
        ((kept 15 (by decide)).trans p.index) ((kept 13 (by decide)).trans p.len) p.bound
      have run := step.later path (by change gpr b 4 = _; rw [regs]; rfl) (by rw [regs]; rfl)
      have fixed : ∀ r ∈ ([3,12,14] : List Reg), gpr b r = gpr s r := by
        intro r mem
        have off := (show ∀ j ∈ ([3,12,14] : List Reg), j ∈ preserved ∧ j ≠ 15 by decide) r mem
        rw [regs,setReg,ite_eq_right off.2,kept r off.1]
      first
      | exact ⟨b,run,fixed⟩
      | rename_i y ys ih
        rw [ite_eq_right (List.cons_ne_nil y ys)] at run
        have next := p.next run.toLocal (by rw [regs]; rfl) (by rw [regs]; exact kept 13 (by decide))
          (by rw [regs]; exact base)
        obtain ⟨t,h,k⟩ := ih next
        exact ⟨t,run.then h,fun r mem => (k r mem).trans (fixed r mem)⟩

theorem scanNameCert (p : FrameAt s 0x1cb1) (x : UInt8) (xs : Bytes)
    (len : gpr s 13 = BitVec.ofNat 64 (x::xs).length) (base : gpr s 2 = lineBuf)
    (bound : (x::xs).length < 8193) (src : ByteSource s lineBuf (x::xs))
    (clean : 0 ∉ (x::xs)) :
    ∃ t, NameScannedCert s t (x::xs) := by
  have h := p.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1cb1 h.wide) 0x1cb4 15
    ((dword s 15 ^^^ dword s 15).setWidth 64) (pinned1cb1 h.wide) h.ip rfl rfl
  rw [BitVec.xor_self] at ga
  have step : LocalPath s a 0x1cb4 0 := .path p pa
    (by change gpr a 4 = _; rw [ga]; rfl) (by rw [ga]; rfl)
  have start : NamePosition a 0 (x::xs) := by
    refine ⟨step.here,by rw [ga]; rfl,by rw [Nat.zero_add,ga]; exact len,
      by rw [ga]; exact base,by rw [Nat.zero_add]; exact bound,?_,clean⟩
    rw [bump_zero]
    exact ⟨fun i lt => (src.read i lt).of_external_eq pa.mem,by rw [pa.mem]; exact src.data⟩
  obtain ⟨t,run,keep⟩ := nameLoopCert start
  refine ⟨t,step.then run,?_⟩
  intro j mem
  have off := (show ∀ j ∈ ([3,12,14] : List Reg), j ≠ 15 by decide) j mem
  rw [keep j mem,ga,setReg,ite_eq_right off]

theorem colonLookupCert (q : FrameAt s 0x1c76) (line : LineData s xs ys k) :
    ∃ t, LocalPath s t (if 58 ∈ xs then 0x1c93 else 0x2161) 0 ∧ gpr t 14 = lineBuf ∧
      (58 ∈ xs → gpr t 0 = bump lineBuf (xs.idxOf 58)) ∧
      ∀ j ∈ ([3,13,15] : List Reg), gpr t j = gpr s j := by
  have h := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1c76 h.wide) 0x1c7d 14 lineBuf
    (pinned1c76 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1c7d h.wide) 0x1c80 7 (gpr a 14)
    (pinned1c7d h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1c80 h.wide) 0x1c85 6 58
    (pinned1c80 h.wide) pb.ip rfl rfl
  have step : LocalPath s c 0x1c85 0 := .path q pc
    (by change gpr c 4 = _; rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨v,call⟩ := pc.toAt.call step.here.point.bank.room 0x13d 0x1c8a 0xffffe4b3
    (pinned1c85 h.wide) rfl rfl (by decide)
  have base : gpr c 7 = lineBuf := by rw [gc,gb,ga]; rfl
  have src : ToolsArgs.CStringAt c (gpr c 7) xs := by rw [base]; exact (step.line line).src
  have room := line.room
  have fit : lineBuf.toNat+8193 ≤ globalEnd := by decide
  have cert := CertStep.ofStep pc.toAt (op1c85 h.wide) ⟨pc.ip,step.here.point.bank.room⟩
    (pinned1c85 h.wide) (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨d,run,kept,arg⟩ := strchrFromCert step.here call cert (by decide) (by decide) src
    (by rw [base]; omega) (x := 58) (by rw [octet,gc]; rfl) (by decide)
  rw [base] at arg
  have null : gpr d 0 = 0 ↔ 58 ∉ xs := by
    rw [arg]
    split
    · rename_i mem
      have lt := List.idxOf_lt_length_of_mem mem
      have nn : bump lineBuf (xs.idxOf 58) ≠ 0 := by
        intro e
        have adr := q.space.line.address (Nat.lt_trans lt room)
        rw [e] at adr
        have : lineBuf.toNat > 0 := by decide
        change 0 = _ at adr
        omega
      exact iff_of_false nn (fun absent => absent mem)
    · exact iff_of_true rfl (by assumption)
  obtain ⟨e,pe,ge,ef⟩ := (ProtectedPath.start run.here.point.here).plain (op := op1c8a h.wide) 0x1c8d
    (pinned1c8a h.wide) run.here.point.rip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := op1c8d h.wide) 0x2161 0x1c93 4
    (pinned1c8d h.wide) pe.ip rfl rfl
  have z : (CoreTransfer.status e).ZF = ((gpr d 0 &&& gpr d 0) == 0) := ef.flags.2.2.2.1
  simp only [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,beq_iff_eq,null,ite_not] at pt
  refine ⟨t,(step.then run).later pt (congrFun (gt.trans ge) 4) (congrFun (gt.trans ge) 5),
    by rw [gt,ge,kept 14 (by decide),gc,gb,ga]; rfl,fun m => by rw [gt,ge,arg,ite_eq_left m],?_⟩
  intro j hj
  have off := (show ∀ j ∈ ([3,13,15] : List Reg), j ∈ preserved ∧
    j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 14 by decide) j hj
  rw [gt,ge,kept j off.1,gc,gb,ga,setReg,ite_eq_right off.2.1,setReg,ite_eq_right off.2.2.1,
    setReg,ite_eq_right off.2.2.2]

theorem countNameCert (h : At s 0x1c9a) (ptr : gpr s 0 = bump lineBuf i)
    (base : gpr s 14 = lineBuf) (lt : i < 8193) :
    ∃ t, ProtectedPath s t (if i = 0 then 0x2161 else 0x1cb1) ∧ Keep s t [2,3,13,14] ∧
      (i ≠ 0 → gpr t 13 = BitVec.ofNat 64 i ∧ gpr t 2 = lineBuf ∧
        gpr t 14 = gpr s 3 ∧ gpr t 3 = gpr s 15) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1c9a h.wide) 0x1c9d 13 (gpr s 0)
    (pinned1c9a h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := ProtectedPath.editEffect (op := op1c9d h.wide) pa 0x1ca0 13 (gpr a 13 - gpr a 14)
    (pinned1c9d h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op1ca0 h.wide) (if cond b 4 then 0x2161 else 0x1ca6)
    (pinned1ca0 h.wide) pb.ip (by
      change (if cond b 4 then pcAt 0x2161 else pcAt 0x1ca6) = _
      cases cond b 4 <;> rfl) rfl
    (endOk := by split <;> decide) (ordinary := by split <;> decide)
  have aa : gpr a 13 = bump lineBuf i := by rw [ga]; exact ptr
  have ab : gpr a 14 = lineBuf := by rw [ga]; exact base
  have f : CoreTransfer.status b = cmpSpec (gpr a 13) (gpr a 14) := sameFlags e.flags
  have addr : (bump lineBuf i).toNat = lineBuf.toNat + i := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat,
      show lineBuf.toNat = 0x100164690 by rfl] <;> omega
  have same : (gpr a 13 == gpr a 14) = decide (i = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,aa,ab,← BitVec.toNat_inj,addr]; omega
  have cf : (CoreTransfer.status b).CF = false := by
    rw [f,Refine.cmpSpec_CF,aa,ab,addr]; exact decide_eq_false (by omega)
  have z : (CoreTransfer.status b).ZF = decide (i = 0) := by rw [f,cmpSpec_ZF,same]
  simp only [CoreTransfer.cond,condHolds_4,z,decide_eq_true_eq] at pc
  by_cases eq : i = 0
  · rw [ite_eq_left eq] at pc ⊢
    refine ⟨c,pc,?_,fun ne => (ne eq).elim⟩
    intro j off
    rw [gc,gb,ga]; simp at off; simp [setReg,off]
  rw [ite_eq_right eq] at pc ⊢
  obtain ⟨d,pd,gd,ed⟩ := ProtectedPath.editEffect (op := op1ca6 h.wide) pc 0x1ca9 2 (gpr c 14)
    (pinned1ca6 h.wide) pc.ip rfl rfl
  obtain ⟨v,pv,gv,ev⟩ := ProtectedPath.editEffect (op := op1ca9 h.wide) pd 0x1cac 14 (gpr d 3)
    (pinned1ca9 h.wide) pd.ip rfl rfl
  obtain ⟨w,pw,gw,ew⟩ := ProtectedPath.editEffect (op := op1cac h.wide) pv 0x1caf 3 (gpr v 15)
    (pinned1cac h.wide) pv.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pw.branch (op := op1caf h.wide) 0x1d04 0x1cb1 6
    (pinned1caf h.wide) pw.ip rfl rfl
  have fc : CoreTransfer.status c = CoreTransfer.status b :=
    ec.agrees.agree .flags (by change _ ∉ [Component.rip]; decide) rfl
  have fd : CoreTransfer.status d = CoreTransfer.status c :=
    ed.agrees.agree .flags (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
  have fv : CoreTransfer.status v = CoreTransfer.status d :=
    ev.agrees.agree .flags (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
  have fw : CoreTransfer.status w = CoreTransfer.status v :=
    ew.agrees.agree .flags (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
  rw [CoreTransfer.cond,condHolds_6,fw,fv,fd,fc,cf,z,decide_eq_false eq] at pt
  refine ⟨t,pt,?_,fun _ => ?_⟩
  · intro j off
    rw [gt,gw,gv,gd,gc,gb,ga]; simp at off; simp [setReg,off]
  · have val : gpr a 13 - gpr a 14 = BitVec.ofNat 64 i := by
      rw [aa,ab,bump,BitVec.add_comm,BitVec.add_sub_cancel]
    rw [gt,gw,gv,gd,gc,gb,val,ga,ptr]
    simp [setReg]
    exact base

structure ValidNameCert (s t : Slot.CPU) (xs name tail : Bytes) : Prop where
  step : LocalPath s t 0x1d04 32
  eq : xs = name ++ 58 :: tail
  split : splitField xs = some (name,trimField tail)
  colon : gpr t 12 = bump lineBuf name.length
  ptr : gpr t 14 = gpr s 3
  other : gpr t 3 = gpr s 15
  saved : HeaderSaved s t

theorem headerNameCert (p : FrameAt s 0x1c76) (line : LineData s xs ys k) :
    ∃ t, (LocalPath s t 0x2161 32 ∧ splitField xs = none) ∨
      ∃ name tail, ValidNameCert s t xs name tail := by
  obtain ⟨a,find,base,ptr,kept⟩ := colonLookupCert p line
  rcases colonParts xs with ⟨no,fail⟩|⟨name,tail,eq,mem,idx,split⟩
  · rw [ite_eq_right no] at find
    exact ⟨a,.inl ⟨find.widen 32,fail⟩⟩
  rw [ite_eq_left mem] at find
  have h := find.here.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start h).edit (op := op1c93 h.wide) 0x1c96 12 (gpr a 0)
    (pinned1c93 h.wide) h.ip rfl rfl
  have before := find.later pb (by change gpr b 4 = _; rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,put⟩ := writeCell before.here (op := op1c96 h.wide) 0x1c9a 68 (dword b 13)
    (pinned1c96 h.wide) ⟨pb.ip,before.here.write 68 4⟩ rfl rfl
  have prior := (before.widen 32).then put.run
  have pos := ptr mem
  rw [idx] at pos
  have len := line.room
  rw [eq,List.length_append,List.length_cons] at len
  have start : gpr c 0 = bump lineBuf name.length := by rw [put.put.regs,gb]; exact pos
  have old : gpr c 14 = lineBuf := by rw [put.put.regs,gb]; exact base
  obtain ⟨d,pd,kd,data⟩ := countNameCert prior.here.point.here start old (by omega)
  have sub : LocalPath c d (if name.length = 0 then 0x2161 else 0x1cb1) 0 :=
    .path prior.here pd (kd 4 (by decide)) (kd 5 (by decide))
  cases name with
  | nil =>
    have bad : LocalPath c d 0x2161 0 := sub
    exact ⟨d,.inl ⟨prior.then (bad.widen 32),by rw [split]; rfl⟩⟩
  | cons x ns =>
    have good : LocalPath c d 0x1cb1 0 := sub
    obtain ⟨length,arg,left,right⟩ := data (by simp)
    have init := prior.then (good.widen 32)
    have src := (init.line line).src
    rw [eq] at src
    have part := src.src.take (x::ns).length
    rw [List.append_assoc,List.take_left] at part
    have clean : (0 : UInt8) ∉ x::ns :=
      fun m => src.clean (List.mem_append.mpr (.inl m))
    obtain ⟨t,run,keep⟩ := scanNameCert init.here x ns length arg (by omega) part clean
    cases ok : (x::ns).all nameChar with
    | false =>
      rw [ok] at run
      have bad : LocalPath d t 0x2161 0 := run
      exact ⟨t,.inl ⟨init.then (bad.widen 32),by rw [split,ok]; rfl⟩⟩
    | true =>
      rw [ok] at run
      have result : LocalPath d t 0x1d04 0 := run
      refine ⟨t,.inr ⟨x::ns,tail,init.then (result.widen 32),eq,
        by rw [split,ok]; rfl,?_,?_,?_,saveHeader p before.toLocal put.put
          (by rw [gb]; exact kept 13 (by decide)) (good.then result).toLocal⟩⟩
      · rw [keep 12 (by decide),kd 12 (by decide),put.put.regs,gb]; exact pos
      · rw [keep 14 (by decide),left,put.put.regs,gb]; exact kept 3 (by decide)
      · rw [keep 3 (by decide),right,put.put.regs,gb]; exact kept 15 (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
