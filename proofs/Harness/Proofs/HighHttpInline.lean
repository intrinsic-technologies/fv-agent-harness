import Harness.Proofs.HighHttpTrim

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
open ToolsArgs (CStringAt)
open Ulib (cByte cMove cNext byteEq)
open Http.Cpu.Inline (equalCons equalMismatch upperMismatch nilTest)

variable {s t u : Slot.CPU} {x : UInt8} {xs ys : Bytes}

namespace FieldCmp
section
variable {top advance stop no yes : Nat} {r : Reg} {mask : List Reg}
    {left right : Slot.CPU → Word}

def Cmp (top advance no : Nat) (r : Reg) (mask : List Reg)
    (left right : Slot.CPU → Word) :=
  ∀ {s : Slot.CPU} {x : UInt8} {ys : Bytes}, At s top → octet s r = x.toBitVec →
    CStringAt s (right s) ys →
    ∃ t, ProtectedPath s t (if lower x = ys.headD 0 then advance else no) ∧ Keep s t mask ∧
      left t = left s ∧ right t = right s

def Next (advance stop top : Nat) (r : Reg) (mask : List Reg)
    (left right : Slot.CPU → Word) :=
  ∀ {s : Slot.CPU} {xs : Bytes}, At s advance → CStringAt s (left s) xs →
    ∃ t, ProtectedPath s t (if xs.headD 0 = 0 then stop else top) ∧ Keep s t mask ∧
      octet t r = (xs.headD 0).toBitVec ∧ left t = left s+1 ∧ right t = right s+1

def ResultCert (s t : Slot.CPU) (stop no : Nat) (mask : List Reg)
    (right : Slot.CPU → Word) (xs ys : Bytes) (cap : Nat := 0) :=
  Keep s t mask ∧ ((ProtectedPath s t no ∧ equal xs ys = false) ∨
    (ProtectedPath s t stop ∧ ∃ rest, CStringAt t (right t) rest ∧ equal xs ys = equal [] rest ∧
      (cap = 0 ∨ (right t).toNat + rest.length < cap)))

theorem ResultCert.before {cap : Nat} (q : ResultCert t u stop no mask right xs ys cap)
    {i : Nat} (p : ProtectedPath s t i) (k : Keep s t mask) : ResultCert s u stop no mask right xs ys cap := by
  refine ⟨fun j off => (q.1 j off).trans (k j off),?_⟩
  rcases q.2 with ⟨h,e⟩|⟨h,e⟩
  · exact .inl ⟨p.join h,e⟩
  · exact .inr ⟨p.join h,e⟩

theorem loop (byteTest : Cmp top advance no r mask left right)
    (more : Next advance stop top r mask left right)
    (h : At s top) (byte : octet s r = x.toBitVec) (nz : x ≠ 0)
    (lhs : CStringAt s (left s) xs) (rhs : CStringAt s (right s) ys) (cap : Nat := 0)
    (bound : cap = 0 ∨ (right s).toNat + ys.length < cap := by exact .inl rfl) :
    ∃ t, ResultCert s t stop no mask right (x::xs) ys cap := by
  induction xs generalizing s x ys
  all_goals
    obtain ⟨a,pa,ka,la,ra⟩ := byteTest h byte rhs
    by_cases ok : lower x = ys.headD 0
    case neg =>
      rw [ite_eq_right ok] at pa
      exact ⟨a,ka,.inl ⟨pa,equalMismatch _ _ _ ok⟩⟩
    rw [ite_eq_left ok] at pa
    cases ys with
    | nil => exact (lowerNZ x nz ok).elim
    | cons y ys =>
      rw [List.headD_cons] at ok
      subst y
      obtain ⟨b,pb,kb,bb,lb,rb⟩ := more pa.toAt (by rw [la]; exact cMove lhs pa.mem)
      rw [la] at lb
      rw [ra] at rb
      have p := pa.join pb
      have k : Keep s b mask := fun j off => (kb j off).trans (ka j off)
      have right' : CStringAt b (right b) ys := by rw [rb]; exact cNext rhs p.mem
      have smaller : cap = 0 ∨ (right b).toNat + ys.length < cap := by
        rcases bound with e|e
        · exact .inl e
        rw [List.length_cons] at e
        have le : (right b).toNat ≤ (right s).toNat + 1 := by
          rw [rb,BitVec.toNat_add]
          exact Nat.mod_le _ _
        exact .inr (by omega)
      first
      | exact ⟨b,k,.inr ⟨p,ys,right',equalCons ..,smaller⟩⟩
      | rename_i z zs ih
        have nonzero : z ≠ 0 := fun eq => lhs.clean (List.mem_cons.mpr (.inl eq.symm))
        rw [List.headD_cons,ite_eq_right nonzero] at p
        have left' : CStringAt b (left b) zs := by rw [lb]; exact cNext lhs p.mem
        obtain ⟨t,rest⟩ := ih p.toAt bb nonzero left' right' smaller
        refine ⟨t,?_⟩
        unfold ResultCert
        rw [equalCons]
        exact rest.before p k

theorem finish (endTest : ∀ {u : Slot.CPU} {rest : Bytes}, At u stop →
      CStringAt u (right u) rest →
      ∃ v, ProtectedPath u v (if equal [] rest then yes else no) ∧ Keep u v mask)
    (res : ResultCert s t stop no mask right xs ys) :
    ∃ u, ProtectedPath s u (if equal xs ys then yes else no) ∧ Keep s u mask := by
  rcases res.2 with ⟨p,e⟩|⟨p,rest,str,e,_⟩
  · rw [e]; exact ⟨t,p,res.1⟩
  obtain ⟨u,q,k⟩ := endTest p.toAt str
  rw [e]
  exact ⟨u,p.join q,fun j off => (k j off).trans (res.1 j off)⟩

end

namespace TypeName

private theorem fold (h : At s 0x1d75) (b : octet s 6 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x1d87 ∧ Keep s t [6,7,8] ∧ dword t 8 = sx (lower x) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1d75 h.wide) 0x1d79 6
    (((octet s 6).signExtend 32).setWidth 64) (pinned1d75 h.wide) h.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1d79 h.wide) 0x1d7c 7
    (((gpr a 6 + (-65#64)).setWidth 32).setWidth 64) (pinned1d79 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1d7c h.wide) 0x1d80 8
    (((gpr c 6 + 32).setWidth 32).setWidth 64) (pinned1d7c h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op1d80 h.wide) 0x1d83
    (pinned1d80 h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op1d83 h.wide) 0x1d87 8
    ((if cond e 3 then dword e 6 else dword e 8).setWidth 64) (pinned1d83 h.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 7) 26 := sameFlags flags.flags
  have aa : gpr a 6 = (sx x).setWidth 64 := by rw [ga,b]; rfl
  have cc : gpr c 6 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 7 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact Http.Cpu.low32 _
  have eax : dword e 6 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 6).setWidth 32 = _
    rw [cc,Http.Cpu.low32]
  have edx : dword e 8 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact Http.Cpu.low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · rw [dword,gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,eax,edx]
    exact (Http.Cpu.low32 _).trans (lowerExact x)

private theorem probe : Cmp 0x1d75 0x1d8f 0x1da6 6 [1,2,6,7,8]
    (fun s : Slot.CPU => gpr s 2) (fun s => gpr s 1) := by
  intro s x ys h byte rhs
  obtain ⟨a,pa,ka,val⟩ := fold h byte
  have src : CStringAt a (gpr a 1) ys := by
    rw [ka 1 (by decide)]; exact cMove rhs pa.mem
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1d87 h.wide) 0x1d8a 6
    (((memLoad a.external (gpr a 1 + 0) 8).signExtend 32).setWidth 64)
    (pinned1d87 h.wide) ⟨pa.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1d8a h.wide) 0x1d8d
    (pinned1d8a h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1d8d h.wide) 0x1da6 0x1d8f 5
    (pinned1d8d h.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 8) (dword c 6) := sameFlags e.flags
  have l : dword c 8 = sx (lower x) := by rw [dword,gc]; exact val
  have r : dword c 6 = sx (ys.headD 0) := by rw [dword,gc,(cByte src).2]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,l,r,upperMismatch] at pt
  refine ⟨t,pt,?_,by dsimp only; rw [gt,gd,gc]; exact ka 2 (by decide),
    by dsimp only; rw [gt,gd,gc]; exact ka 1 (by decide)⟩
  intro j off
  rw [gt,gd,gc,setReg,ite_eq_right (by simp at off; simp [off])]
  apply ka; simp at off; simp [off]

private theorem nextByte : Next 0x1d8f 0x1d9d 0x1d75 6 [1,2,6,7,8]
    (fun s : Slot.CPU => gpr s 2) (fun s => gpr s 1) := by
  intro s xs h lhs
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1d8f h.wide) 0x1d92 1
    (gpr s 1 + 1) (pinned1d8f h.wide) h.ip rfl rfl
  have src : CStringAt a (gpr a 2) xs := by rw [ga]; exact cMove lhs pa.mem
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1d92 h.wide) 0x1d95 6
    (mergeGPR 8 (memLoad a.external (gpr a 2 + 0) 8) (gpr a 6))
    (pinned1d92 h.wide) ⟨pa.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1d95 h.wide) 0x1d98 2
    (gpr b 2 + 1) (pinned1d95 h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1d98 h.wide) 0x1d9b
    (pinned1d98 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1d9b h.wide) 0x1d75 0x1d9d 5
    (pinned1d9b h.wide) pd.ip rfl rfl
  have byte : octet c 6 = (xs.headD 0).toBitVec := by
    rw [octet,gc,gb,(cByte src).2]; exact narrow _ _
  have zf : (CoreTransfer.status d).ZF = ((octet c 6 &&& octet c 6) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self,byte,byteEq] at pt
  have site : (if !decide (xs.headD 0 = 0) then 0x1d75 else 0x1d9d : Nat) =
      (if xs.headD 0 = 0 then 0x1d9d else 0x1d75) := by simp
  rw [site] at pt
  refine ⟨t,pt,?_,by rw [octet,gt,gd]; exact byte,by dsimp only; rw [gt,gd,gc,gb,ga]; rfl,
    by dsimp only; rw [gt,gd,gc,gb,ga]; rfl⟩
  intro j off
  rw [gt,gd,gc,gb,ga]; simp at off; simp [setReg,off]

private theorem endTest (h : At s 0x1d9d) (rhs : CStringAt s (gpr s 1) ys) :
    ∃ t, ProtectedPath s t (if equal [] ys then 0x1ed3 else 0x1da6) ∧ Keep s t [1,2,6,7,8] := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1d9d h.wide) 0x1da0
    (pinned1d9d h.wide) ⟨h.ip,(cByte rhs).1⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1da0 h.wide) 0x1ed3 0x1da6 4
    (pinned1da0 h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external (gpr s 1+0) 8) 0 :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,(cByte rhs).2,byteEq] at pt
  simp only [decide_eq_true_eq,nilTest rhs] at pt
  exact ⟨t,pt,fun j _ => congrFun (gt.trans ga) j⟩

theorem run (h : At s 0x1d57) (byte : octet s 0 = x.toBitVec)
    (lhs : CStringAt s lineBuf (x::xs)) (rhs : CStringAt s (pcAt 0x2776b) (literal "content-type")) :
    ∃ t, ProtectedPath s t (if equal (x::xs) (literal "content-type") then 0x1ed3 else 0x1da6) ∧
      Keep s t [1,2,3,6,7,8] ∧ gpr t 3 = gpr s 14 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1d57 h.wide) 0x1d5e 1 (pcAt 0x2776b)
    (pinned1d57 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1d5e h.wide) 0x1d60 (pinned1d5e h.wide) pa.ip rfl rfl
  obtain ⟨v,pv,gv,ev⟩ := ProtectedPath.editEffect (op := op1d60 h.wide) pb 0x1d63 3 (gpr b 14)
    (pinned1d60 h.wide) pb.ip rfl rfl
  have flag : CoreTransfer.status v = CoreTransfer.status b :=
    ev.agrees.agree .flags (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
  obtain ⟨c,pc,gc⟩ := pv.branch (op := op1d63 h.wide) 0x1d9d 0x1d65 4
    (pinned1d63 h.wide) pv.ip rfl rfl
  have zf : (CoreTransfer.status b).ZF = ((octet a 0 &&& octet a 0) == 0) := e.flags.2.2.2.1
  have nz : x ≠ 0 := fun e => lhs.clean (List.mem_cons.mpr (.inl e.symm))
  have al : octet a 0 = x.toBitVec := by rw [octet,ga]; exact byte
  rw [CoreTransfer.cond,condHolds_4,flag,zf,BitVec.and_self,al,byteEq,decide_eq_false nz] at pc
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1d65 h.wide) 0x1d6c 2 (lineBuf+1)
    (pinned1d65 h.wide) pc.ip rfl rfl
  obtain ⟨m,pm,gm⟩ := pd.edit (op := op1d6c h.wide) 0x1d6e 6 ((dword d 0).setWidth 64)
    (pinned1d6c h.wide) pd.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pm.edit (op := op1d6e h.wide) 0x1d75 1 (pcAt 0x2776b)
    (pinned1d6e h.wide) pm.ip rfl rfl
  have lo : octet u 6 = x.toBitVec := by
    rw [octet,gu,gm]
    change ((dword d 0).setWidth 64).setWidth 8 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),dword,
      BitVec.setWidth_setWidth_of_le _ (by decide),gd,gc,gv,gb,ga]
    exact byte
  have l : CStringAt u (gpr u 2) xs := by rw [gu,gm,gd]; exact cNext lhs pu.mem
  have r : CStringAt u (gpr u 1) (literal "content-type") := by rw [gu]; exact cMove rhs pu.mem
  obtain ⟨w,result⟩ := loop probe nextByte pu.toAt lo nz l r
  obtain ⟨t,pt,kt⟩ := finish (yes := 0x1ed3) (fun a b => endTest a b) result
  refine ⟨t,pu.join pt,?_,by rw [kt 3 (by decide),gu,gm,gd,gc,gv,gb,ga]; rfl⟩
  intro j off
  rw [kt j (by simp at off; simp [off]),gu,gm,gd,gc,gv,gb,ga]; simp at off; simp [setReg,off]

end TypeName

namespace LengthName

private theorem fold (h : At s 0x1dc1) (b : octet s 6 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x1dd3 ∧ Keep s t [6,7,8] ∧ dword t 8 = sx (lower x) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1dc1 h.wide) 0x1dc5 6
    (((octet s 6).signExtend 32).setWidth 64) (pinned1dc1 h.wide) h.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1dc5 h.wide) 0x1dc8 7
    (((gpr a 6 + (-65#64)).setWidth 32).setWidth 64) (pinned1dc5 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1dc8 h.wide) 0x1dcc 8
    (((gpr c 6 + 32).setWidth 32).setWidth 64) (pinned1dc8 h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op1dcc h.wide) 0x1dcf
    (pinned1dcc h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op1dcf h.wide) 0x1dd3 8
    ((if cond e 3 then dword e 6 else dword e 8).setWidth 64) (pinned1dcf h.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 7) 26 := sameFlags flags.flags
  have aa : gpr a 6 = (sx x).setWidth 64 := by rw [ga,b]; rfl
  have cc : gpr c 6 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 7 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact Http.Cpu.low32 _
  have eax : dword e 6 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 6).setWidth 32 = _
    rw [cc,Http.Cpu.low32]
  have edx : dword e 8 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact Http.Cpu.low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · rw [dword,gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,eax,edx]
    exact (Http.Cpu.low32 _).trans (lowerExact x)

private theorem probe : Cmp 0x1dc1 0x1ddb 0x1df2 6 [1,2,6,7,8]
    (fun s : Slot.CPU => gpr s 2) (fun s => gpr s 1) := by
  intro s x ys h byte rhs
  obtain ⟨a,pa,ka,val⟩ := fold h byte
  have src : CStringAt a (gpr a 1) ys := by
    rw [ka 1 (by decide)]; exact cMove rhs pa.mem
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1dd3 h.wide) 0x1dd6 6
    (((memLoad a.external (gpr a 1 + 0) 8).signExtend 32).setWidth 64)
    (pinned1dd3 h.wide) ⟨pa.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1dd6 h.wide) 0x1dd9
    (pinned1dd6 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1dd9 h.wide) 0x1df2 0x1ddb 5
    (pinned1dd9 h.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 8) (dword c 6) := sameFlags e.flags
  have l : dword c 8 = sx (lower x) := by rw [dword,gc]; exact val
  have r : dword c 6 = sx (ys.headD 0) := by rw [dword,gc,(cByte src).2]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,l,r,upperMismatch] at pt
  refine ⟨t,pt,?_,by dsimp only; rw [gt,gd,gc]; exact ka 2 (by decide),
    by dsimp only; rw [gt,gd,gc]; exact ka 1 (by decide)⟩
  intro j off
  rw [gt,gd,gc,setReg,ite_eq_right (by simp at off; simp [off])]
  apply ka; simp at off; simp [off]

private theorem nextByte : Next 0x1ddb 0x1de9 0x1dc1 6 [1,2,6,7,8]
    (fun s : Slot.CPU => gpr s 2) (fun s => gpr s 1) := by
  intro s xs h lhs
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1ddb h.wide) 0x1dde 1
    (gpr s 1 + 1) (pinned1ddb h.wide) h.ip rfl rfl
  have src : CStringAt a (gpr a 2) xs := by rw [ga]; exact cMove lhs pa.mem
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1dde h.wide) 0x1de1 6
    (mergeGPR 8 (memLoad a.external (gpr a 2 + 0) 8) (gpr a 6))
    (pinned1dde h.wide) ⟨pa.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1de1 h.wide) 0x1de4 2
    (gpr b 2 + 1) (pinned1de1 h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1de4 h.wide) 0x1de7
    (pinned1de4 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1de7 h.wide) 0x1dc1 0x1de9 5
    (pinned1de7 h.wide) pd.ip rfl rfl
  have byte : octet c 6 = (xs.headD 0).toBitVec := by
    rw [octet,gc,gb,(cByte src).2]; exact narrow _ _
  have zf : (CoreTransfer.status d).ZF = ((octet c 6 &&& octet c 6) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self,byte,byteEq] at pt
  have site : (if !decide (xs.headD 0 = 0) then 0x1dc1 else 0x1de9 : Nat) =
      (if xs.headD 0 = 0 then 0x1de9 else 0x1dc1) := by simp
  rw [site] at pt
  refine ⟨t,pt,?_,by rw [octet,gt,gd]; exact byte,by dsimp only; rw [gt,gd,gc,gb,ga]; rfl,
    by dsimp only; rw [gt,gd,gc,gb,ga]; rfl⟩
  intro j off
  rw [gt,gd,gc,gb,ga]; simp at off; simp [setReg,off]

private theorem endTest (h : At s 0x1de9) (rhs : CStringAt s (gpr s 1) ys) :
    ∃ t, ProtectedPath s t (if equal [] ys then 0x1f6f else 0x1df2) ∧ Keep s t [1,2,6,7,8] := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1de9 h.wide) 0x1dec
    (pinned1de9 h.wide) ⟨h.ip,(cByte rhs).1⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1dec h.wide) 0x1f6f 0x1df2 4
    (pinned1dec h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external (gpr s 1+0) 8) 0 :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,(cByte rhs).2,byteEq] at pt
  simp only [decide_eq_true_eq,nilTest rhs] at pt
  exact ⟨t,pt,fun j _ => congrFun (gt.trans ga) j⟩

theorem run (h : At s 0x1da6) (byte : octet s 0 = x.toBitVec)
    (lhs : CStringAt s lineBuf (x::xs)) (rhs : CStringAt s (pcAt 0x27483) (literal "content-length")) :
    ∃ t, ProtectedPath s t (if equal (x::xs) (literal "content-length") then 0x1f6f else 0x1df2) ∧
      Keep s t [1,2,6,7,8] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1da6 h.wide) 0x1dad 1 (pcAt 0x27483)
    (pinned1da6 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1dad h.wide) 0x1daf (pinned1dad h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1daf h.wide) 0x1de9 0x1db1 4
    (pinned1daf h.wide) pb.ip rfl rfl
  have zf : (CoreTransfer.status b).ZF = ((octet a 0 &&& octet a 0) == 0) := e.flags.2.2.2.1
  have nz : x ≠ 0 := fun e => lhs.clean (List.mem_cons.mpr (.inl e.symm))
  have al : octet a 0 = x.toBitVec := by rw [octet,ga]; exact byte
  rw [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,al,byteEq,decide_eq_false nz] at pc
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1db1 h.wide) 0x1db8 2 (lineBuf+1)
    (pinned1db1 h.wide) pc.ip rfl rfl
  obtain ⟨m,pm,gm⟩ := pd.edit (op := op1db8 h.wide) 0x1dba 6 ((dword d 0).setWidth 64)
    (pinned1db8 h.wide) pd.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pm.edit (op := op1dba h.wide) 0x1dc1 1 (pcAt 0x27483)
    (pinned1dba h.wide) pm.ip rfl rfl
  have lo : octet u 6 = x.toBitVec := by
    rw [octet,gu,gm]
    change ((dword d 0).setWidth 64).setWidth 8 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),dword,
      BitVec.setWidth_setWidth_of_le _ (by decide),gd,gc,gb,ga]
    exact byte
  have l : CStringAt u (gpr u 2) xs := by rw [gu,gm,gd]; exact cNext lhs pu.mem
  have r : CStringAt u (gpr u 1) (literal "content-length") := by rw [gu]; exact cMove rhs pu.mem
  obtain ⟨w,result⟩ := loop probe nextByte pu.toAt lo nz l r
  obtain ⟨t,pt,kt⟩ := finish (yes := 0x1f6f) (fun a b => endTest a b) result
  refine ⟨t,pu.join pt,?_⟩
  intro j off
  rw [kt j off,gu,gm,gd,gc,gb,ga]; simp at off; simp [setReg,off]

end LengthName

namespace TransferName

private theorem fold (h : At s 0x1e0d) (b : octet s 6 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x1e1f ∧ Keep s t [6,7,8] ∧ dword t 8 = sx (lower x) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1e0d h.wide) 0x1e11 6
    (((octet s 6).signExtend 32).setWidth 64) (pinned1e0d h.wide) h.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1e11 h.wide) 0x1e14 7
    (((gpr a 6 + (-65#64)).setWidth 32).setWidth 64) (pinned1e11 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1e14 h.wide) 0x1e18 8
    (((gpr c 6 + 32).setWidth 32).setWidth 64) (pinned1e14 h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op1e18 h.wide) 0x1e1b
    (pinned1e18 h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op1e1b h.wide) 0x1e1f 8
    ((if cond e 3 then dword e 6 else dword e 8).setWidth 64) (pinned1e1b h.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 7) 26 := sameFlags flags.flags
  have aa : gpr a 6 = (sx x).setWidth 64 := by rw [ga,b]; rfl
  have cc : gpr c 6 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 7 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact Http.Cpu.low32 _
  have eax : dword e 6 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 6).setWidth 32 = _
    rw [cc,Http.Cpu.low32]
  have edx : dword e 8 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact Http.Cpu.low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · rw [dword,gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,eax,edx]
    exact (Http.Cpu.low32 _).trans (lowerExact x)

private theorem probe : Cmp 0x1e0d 0x1e27 0x1e3e 6 [1,2,6,7,8]
    (fun s : Slot.CPU => gpr s 2) (fun s => gpr s 1) := by
  intro s x ys h byte rhs
  obtain ⟨a,pa,ka,val⟩ := fold h byte
  have src : CStringAt a (gpr a 1) ys := by
    rw [ka 1 (by decide)]; exact cMove rhs pa.mem
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1e1f h.wide) 0x1e22 6
    (((memLoad a.external (gpr a 1 + 0) 8).signExtend 32).setWidth 64)
    (pinned1e1f h.wide) ⟨pa.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1e22 h.wide) 0x1e25
    (pinned1e22 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1e25 h.wide) 0x1e3e 0x1e27 5
    (pinned1e25 h.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 8) (dword c 6) := sameFlags e.flags
  have l : dword c 8 = sx (lower x) := by rw [dword,gc]; exact val
  have r : dword c 6 = sx (ys.headD 0) := by rw [dword,gc,(cByte src).2]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,l,r,upperMismatch] at pt
  refine ⟨t,pt,?_,by dsimp only; rw [gt,gd,gc]; exact ka 2 (by decide),
    by dsimp only; rw [gt,gd,gc]; exact ka 1 (by decide)⟩
  intro j off
  rw [gt,gd,gc,setReg,ite_eq_right (by simp at off; simp [off])]
  apply ka; simp at off; simp [off]

private theorem nextByte : Next 0x1e27 0x1e35 0x1e0d 6 [1,2,6,7,8]
    (fun s : Slot.CPU => gpr s 2) (fun s => gpr s 1) := by
  intro s xs h lhs
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1e27 h.wide) 0x1e2a 1
    (gpr s 1 + 1) (pinned1e27 h.wide) h.ip rfl rfl
  have src : CStringAt a (gpr a 2) xs := by rw [ga]; exact cMove lhs pa.mem
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1e2a h.wide) 0x1e2d 6
    (mergeGPR 8 (memLoad a.external (gpr a 2 + 0) 8) (gpr a 6))
    (pinned1e2a h.wide) ⟨pa.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1e2d h.wide) 0x1e30 2
    (gpr b 2 + 1) (pinned1e2d h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1e30 h.wide) 0x1e33
    (pinned1e30 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1e33 h.wide) 0x1e0d 0x1e35 5
    (pinned1e33 h.wide) pd.ip rfl rfl
  have byte : octet c 6 = (xs.headD 0).toBitVec := by
    rw [octet,gc,gb,(cByte src).2]; exact narrow _ _
  have zf : (CoreTransfer.status d).ZF = ((octet c 6 &&& octet c 6) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self,byte,byteEq] at pt
  have site : (if !decide (xs.headD 0 = 0) then 0x1e0d else 0x1e35 : Nat) =
      (if xs.headD 0 = 0 then 0x1e35 else 0x1e0d) := by simp
  rw [site] at pt
  refine ⟨t,pt,?_,by rw [octet,gt,gd]; exact byte,by dsimp only; rw [gt,gd,gc,gb,ga]; rfl,
    by dsimp only; rw [gt,gd,gc,gb,ga]; rfl⟩
  intro j off
  rw [gt,gd,gc,gb,ga]; simp at off; simp [setReg,off]

private theorem endTest (h : At s 0x1e35) (rhs : CStringAt s (gpr s 1) ys) :
    ∃ t, ProtectedPath s t (if equal [] ys then 0x1fbc else 0x1e3e) ∧ Keep s t [1,2,6,7,8] := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1e35 h.wide) 0x1e38
    (pinned1e35 h.wide) ⟨h.ip,(cByte rhs).1⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1e38 h.wide) 0x1fbc 0x1e3e 4
    (pinned1e38 h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external (gpr s 1+0) 8) 0 :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,(cByte rhs).2,byteEq] at pt
  simp only [decide_eq_true_eq,nilTest rhs] at pt
  exact ⟨t,pt,fun j _ => congrFun (gt.trans ga) j⟩

theorem run (h : At s 0x1df2) (byte : octet s 0 = x.toBitVec)
    (lhs : CStringAt s lineBuf (x::xs)) (rhs : CStringAt s (pcAt 0x27552) (literal "transfer-encoding")) :
    ∃ t, ProtectedPath s t (if equal (x::xs) (literal "transfer-encoding") then 0x1fbc else 0x1e3e) ∧
      Keep s t [1,2,6,7,8] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1df2 h.wide) 0x1df9 1 (pcAt 0x27552)
    (pinned1df2 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1df9 h.wide) 0x1dfb (pinned1df9 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1dfb h.wide) 0x1e35 0x1dfd 4
    (pinned1dfb h.wide) pb.ip rfl rfl
  have zf : (CoreTransfer.status b).ZF = ((octet a 0 &&& octet a 0) == 0) := e.flags.2.2.2.1
  have nz : x ≠ 0 := fun e => lhs.clean (List.mem_cons.mpr (.inl e.symm))
  have al : octet a 0 = x.toBitVec := by rw [octet,ga]; exact byte
  rw [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,al,byteEq,decide_eq_false nz] at pc
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1dfd h.wide) 0x1e04 2 (lineBuf+1)
    (pinned1dfd h.wide) pc.ip rfl rfl
  obtain ⟨m,pm,gm⟩ := pd.edit (op := op1e04 h.wide) 0x1e06 6 ((dword d 0).setWidth 64)
    (pinned1e04 h.wide) pd.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pm.edit (op := op1e06 h.wide) 0x1e0d 1 (pcAt 0x27552)
    (pinned1e06 h.wide) pm.ip rfl rfl
  have lo : octet u 6 = x.toBitVec := by
    rw [octet,gu,gm]
    change ((dword d 0).setWidth 64).setWidth 8 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),dword,
      BitVec.setWidth_setWidth_of_le _ (by decide),gd,gc,gb,ga]
    exact byte
  have l : CStringAt u (gpr u 2) xs := by rw [gu,gm,gd]; exact cNext lhs pu.mem
  have r : CStringAt u (gpr u 1) (literal "transfer-encoding") := by rw [gu]; exact cMove rhs pu.mem
  obtain ⟨w,result⟩ := loop probe nextByte pu.toAt lo nz l r
  obtain ⟨t,pt,kt⟩ := finish (yes := 0x1fbc) (fun a b => endTest a b) result
  refine ⟨t,pu.join pt,?_⟩
  intro j off
  rw [kt j off,gu,gm,gd,gc,gb,ga]; simp at off; simp [setReg,off]

end TransferName

namespace EncodingName

private theorem fold (h : At s 0x1e57) (b : octet s 0 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x1e66 ∧ Keep s t [0,6,7] ∧ dword t 7 = sx (lower x) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1e57 h.wide) 0x1e5a 0
    (((octet s 0).signExtend 32).setWidth 64) (pinned1e57 h.wide) h.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1e5a h.wide) 0x1e5d 6
    (((gpr a 0 + (-65#64)).setWidth 32).setWidth 64) (pinned1e5a h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1e5d h.wide) 0x1e60 7
    (((gpr c 0 + 32).setWidth 32).setWidth 64) (pinned1e5d h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op1e60 h.wide) 0x1e63
    (pinned1e60 h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op1e63 h.wide) 0x1e66 7
    ((if cond e 3 then dword e 0 else dword e 7).setWidth 64) (pinned1e63 h.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 6) 26 := sameFlags flags.flags
  have aa : gpr a 0 = (sx x).setWidth 64 := by rw [ga,b]; rfl
  have cc : gpr c 0 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 6 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact Http.Cpu.low32 _
  have eax : dword e 0 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 0).setWidth 32 = _
    rw [cc,Http.Cpu.low32]
  have edx : dword e 7 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact Http.Cpu.low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · rw [dword,gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,eax,edx]
    exact (Http.Cpu.low32 _).trans (lowerExact x)

private theorem probe : Cmp 0x1e57 0x1e6d 0x1e82 0 [0,1,2,6,7]
    (fun s : Slot.CPU => gpr s 2) (fun s => gpr s 1) := by
  intro s x ys h byte rhs
  obtain ⟨a,pa,ka,val⟩ := fold h byte
  have src : CStringAt a (gpr a 1) ys := by
    rw [ka 1 (by decide)]; exact cMove rhs pa.mem
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1e66 h.wide) 0x1e69 0
    (((memLoad a.external (gpr a 1 + 0) 8).signExtend 32).setWidth 64)
    (pinned1e66 h.wide) ⟨pa.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1e69 h.wide) 0x1e6b
    (pinned1e69 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1e6b h.wide) 0x1e82 0x1e6d 5
    (pinned1e6b h.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 7) (dword c 0) := sameFlags e.flags
  have l : dword c 7 = sx (lower x) := by rw [dword,gc]; exact val
  have r : dword c 0 = sx (ys.headD 0) := by rw [dword,gc,(cByte src).2]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,l,r,upperMismatch] at pt
  refine ⟨t,pt,?_,by dsimp only; rw [gt,gd,gc]; exact ka 2 (by decide),
    by dsimp only; rw [gt,gd,gc]; exact ka 1 (by decide)⟩
  intro j off
  rw [gt,gd,gc,setReg,ite_eq_right (by simp at off; simp [off])]
  apply ka; simp at off; simp [off]

private theorem nextByte : Next 0x1e6d 0x1e79 0x1e57 0 [0,1,2,6,7]
    (fun s : Slot.CPU => gpr s 2) (fun s => gpr s 1) := by
  intro s xs h lhs
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1e6d h.wide) 0x1e70 1
    (gpr s 1 + 1) (pinned1e6d h.wide) h.ip rfl rfl
  have src : CStringAt a (gpr a 2) xs := by rw [ga]; exact cMove lhs pa.mem
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1e70 h.wide) 0x1e72 0
    (mergeGPR 8 (memLoad a.external (gpr a 2 + 0) 8) (gpr a 0))
    (pinned1e70 h.wide) ⟨pa.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1e72 h.wide) 0x1e75 2
    (gpr b 2 + 1) (pinned1e72 h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1e75 h.wide) 0x1e77
    (pinned1e75 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1e77 h.wide) 0x1e57 0x1e79 5
    (pinned1e77 h.wide) pd.ip rfl rfl
  have byte : octet c 0 = (xs.headD 0).toBitVec := by
    rw [octet,gc,gb,(cByte src).2]; exact narrow _ _
  have zf : (CoreTransfer.status d).ZF = ((octet c 0 &&& octet c 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self,byte,byteEq] at pt
  have site : (if !decide (xs.headD 0 = 0) then 0x1e57 else 0x1e79 : Nat) =
      (if xs.headD 0 = 0 then 0x1e79 else 0x1e57) := by simp
  rw [site] at pt
  refine ⟨t,pt,?_,by rw [octet,gt,gd]; exact byte,by dsimp only; rw [gt,gd,gc,gb,ga]; rfl,
    by dsimp only; rw [gt,gd,gc,gb,ga]; rfl⟩
  intro j off
  rw [gt,gd,gc,gb,ga]; simp at off; simp [setReg,off]

private theorem endTest (h : At s 0x1e79) (rhs : CStringAt s (gpr s 1) ys) :
    ∃ t, ProtectedPath s t (if equal [] ys then 0x2038 else 0x1e82) ∧ Keep s t [0,1,2,6,7] := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1e79 h.wide) 0x1e7c
    (pinned1e79 h.wide) ⟨h.ip,(cByte rhs).1⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1e7c h.wide) 0x2038 0x1e82 4
    (pinned1e7c h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external (gpr s 1+0) 8) 0 :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,(cByte rhs).2,byteEq] at pt
  simp only [decide_eq_true_eq,nilTest rhs] at pt
  exact ⟨t,pt,fun j _ => congrFun (gt.trans ga) j⟩

theorem run (h : At s 0x1e3e) (byte : octet s 0 = x.toBitVec)
    (lhs : CStringAt s lineBuf (x::xs)) (rhs : CStringAt s (pcAt 0x271f3) (literal "content-encoding")) :
    ∃ t, ProtectedPath s t (if equal (x::xs) (literal "content-encoding") then 0x2038 else 0x1e82) ∧
      Keep s t [0,1,2,6,7] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1e3e h.wide) 0x1e45 1 (pcAt 0x271f3)
    (pinned1e3e h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1e45 h.wide) 0x1e47 (pinned1e45 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1e47 h.wide) 0x1e79 0x1e49 4
    (pinned1e47 h.wide) pb.ip rfl rfl
  have zf : (CoreTransfer.status b).ZF = ((octet a 0 &&& octet a 0) == 0) := e.flags.2.2.2.1
  have nz : x ≠ 0 := fun e => lhs.clean (List.mem_cons.mpr (.inl e.symm))
  have al : octet a 0 = x.toBitVec := by rw [octet,ga]; exact byte
  rw [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,al,byteEq,decide_eq_false nz] at pc
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1e49 h.wide) 0x1e50 2 (lineBuf+1)
    (pinned1e49 h.wide) pc.ip rfl rfl
  obtain ⟨u,pu,gu⟩ := pd.edit (op := op1e50 h.wide) 0x1e57 1 (pcAt 0x271f3)
    (pinned1e50 h.wide) pd.ip rfl rfl
  have lo : octet u 0 = x.toBitVec := by
    rw [octet,gu,gd,gc,gb,ga]; exact byte
  have l : CStringAt u (gpr u 2) xs := by rw [gu,gd]; exact cNext lhs pu.mem
  have r : CStringAt u (gpr u 1) (literal "content-encoding") := by rw [gu]; exact cMove rhs pu.mem
  obtain ⟨w,result⟩ := loop probe nextByte pu.toAt lo nz l r
  obtain ⟨t,pt,kt⟩ := finish (yes := 0x2038) (fun a b => endTest a b) result
  refine ⟨t,pu.join pt,?_⟩
  intro j off
  rw [kt j off,gu,gd,gc,gb,ga]; simp at off; simp [setReg,off]

end EncodingName

namespace JsonPlain

private theorem fold (h : At s 0x1eec) (b : octet s 2 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x1efb ∧ Keep s t [2,6,7] ∧ dword t 7 = sx (lower x) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1eec h.wide) 0x1eef 2
    (((octet s 2).signExtend 32).setWidth 64) (pinned1eec h.wide) h.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1eef h.wide) 0x1ef2 6
    (((gpr a 2 + (-65#64)).setWidth 32).setWidth 64) (pinned1eef h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1ef2 h.wide) 0x1ef5 7
    (((gpr c 2 + 32).setWidth 32).setWidth 64) (pinned1ef2 h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op1ef5 h.wide) 0x1ef8
    (pinned1ef5 h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op1ef8 h.wide) 0x1efb 7
    ((if cond e 3 then dword e 2 else dword e 7).setWidth 64) (pinned1ef8 h.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 6) 26 := sameFlags flags.flags
  have aa : gpr a 2 = (sx x).setWidth 64 := by rw [ga,b]; rfl
  have cc : gpr c 2 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 6 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact Http.Cpu.low32 _
  have eax : dword e 2 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 2).setWidth 32 = _
    rw [cc,Http.Cpu.low32]
  have edx : dword e 7 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact Http.Cpu.low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · rw [dword,gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,eax,edx]
    exact (Http.Cpu.low32 _).trans (lowerExact x)

private def left (s : Slot.CPU) := gpr s 13 + gpr s 1 + 2
private def right (s : Slot.CPU) := gpr s 1 + gpr s 15

private theorem probe : Cmp 0x1eec 0x1f04 0x1f1c 2 [1,2,6,7]
    left right := by
  intro s x ys h byte rhs
  obtain ⟨a,pa,ka,val⟩ := fold h byte
  have equalAddr : gpr a 1 + (gpr a 15 <<< (0 : Nat)) + 0 = right s + 0 := by
    rw [BitVec.shiftLeft_zero,ka 1 (by decide),ka 15 (by decide)]; rfl
  have src := (cByte rhs).1.of_external_eq pa.mem
  rw [← equalAddr] at src
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1efb h.wide) 0x1f00 2
    (((memLoad a.external (gpr a 1 + (gpr a 15 <<< (0 : Nat)) + 0) 8).signExtend 32).setWidth 64)
    (pinned1efb h.wide) ⟨pa.ip,src⟩ rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1f00 h.wide) 0x1f02
    (pinned1f00 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1f02 h.wide) 0x1f1c 0x1f04 5
    (pinned1f02 h.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 7) (dword c 2) := sameFlags e.flags
  have l : dword c 7 = sx (lower x) := by rw [dword,gc]; exact val
  have r : dword c 2 = sx (ys.headD 0) := by
    rw [dword,gc,equalAddr,pa.mem,(cByte rhs).2]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,l,r,upperMismatch] at pt
  have k : Keep s t [2,6,7] := by
    intro j off
    rw [gt,gd,gc]; simp at off; simp [setReg,off]
    apply ka; simp [off]
  refine ⟨t,pt,fun j off => k j (by simp at off; simp [off]),?_,?_⟩
  · rw [left,left,k 13 (by decide),k 1 (by decide)]
  · rw [right,right,k 1 (by decide),k 15 (by decide)]

private theorem nextByte : Next 0x1f04 0x1f10 0x1eec 2 [1,2,6,7]
    left right := by
  intro s xs h lhs
  have addr : gpr s 13 + (gpr s 1 <<< (0 : Nat)) + 2 = left s+0 := by
    rw [BitVec.shiftLeft_zero]; exact (BitVec.add_zero _).symm
  have read := (cByte lhs).1
  rw [← addr] at read
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1f04 h.wide) 0x1f09 2
    (mergeGPR 8 (memLoad s.external (gpr s 13 + (gpr s 1 <<< (0 : Nat)) + 2) 8) (gpr s 2))
    (pinned1f04 h.wide) ⟨h.ip,read⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1f09 h.wide) 0x1f0c 1
    (gpr a 1 + 1) (pinned1f09 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1f0c h.wide) 0x1f0e
    (pinned1f0c h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1f0e h.wide) 0x1eec 0x1f10 5
    (pinned1f0e h.wide) pd.ip rfl rfl
  have byte : octet c 2 = (xs.headD 0).toBitVec := by
    rw [octet,gc,ga,addr,(cByte lhs).2]; exact narrow _ _
  have zf : (CoreTransfer.status d).ZF = ((octet c 2 &&& octet c 2) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self,byte,byteEq] at pt
  have site : (if !decide (xs.headD 0 = 0) then 0x1eec else 0x1f10 : Nat) =
      (if xs.headD 0 = 0 then 0x1f10 else 0x1eec) := by simp
  rw [site] at pt
  refine ⟨t,pt,?_,by rw [octet,gt,gd]; exact byte,?_,?_⟩
  · intro j off
    rw [gt,gd,gc,ga]; simp at off; simp [setReg,off]
  · rw [left,left,gt,gd,gc,ga]
    change gpr s 13 + (gpr s 1 + 1) + 2 = _
    simp only [BitVec.add_assoc]; rfl
  · rw [right,right,gt,gd,gc,ga]
    change gpr s 1 + 1 + gpr s 15 = _
    rw [BitVec.add_assoc,BitVec.add_comm 1,← BitVec.add_assoc]

private theorem terminal (h : At s 0x1f10) (str : CStringAt s (right s) ys) :
    ∃ t, ProtectedPath s t 0x1f13 ∧ Keep s t [1,2,6,7] ∧ CStringAt t (gpr t 1) ys := by
  obtain ⟨t,pt,gt⟩ := (ProtectedPath.start h).edit (op := op1f10 h.wide) 0x1f13 1 (gpr s 1 + gpr s 15)
    (pinned1f10 h.wide) h.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt]; exact cMove str pt.mem⟩
  intro j off
  rw [gt]; simp at off; simp [setReg,off]

theorem run (h : At s 0x1ee1) (byte : octet s 0 = (xs.headD 0).toBitVec)
    (prev : gpr s 13+1 = gpr s 12) (lhs : CStringAt s (gpr s 12) xs)
    (rhs : CStringAt s (gpr s 15) (literal "application/json")) :
    ∃ t, ResultCert s t 0x1f13 0x1f1c [1,2,6,7] (fun u => gpr u 1) xs (literal "application/json") := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1ee1 h.wide) 0x1ee4 1 (gpr s 15)
    (pinned1ee1 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1ee4 h.wide) 0x1ee6 (pinned1ee4 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1ee6 h.wide) 0x1f13 0x1ee8 4
    (pinned1ee6 h.wide) pb.ip rfl rfl
  have zf : (CoreTransfer.status b).ZF = ((octet a 0 &&& octet a 0) == 0) := e.flags.2.2.2.1
  have al : octet a 0 = (xs.headD 0).toBitVec := by rw [octet,ga]; exact byte
  rw [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,al,byteEq] at pc
  cases xs with
  | nil =>
    have src : CStringAt c (gpr c 1) (literal "application/json") := by
      rw [gc,gb,ga]; exact cMove rhs pc.mem
    refine ⟨c,?_,.inr ⟨pc,_,src,rfl,.inl rfl⟩⟩
    intro j off
    rw [gc,gb,ga]; simp at off; simp [setReg,off]
  | cons x xs =>
    have nz : x ≠ 0 := fun e => lhs.clean (List.mem_cons.mpr (.inl e.symm))
    rw [List.headD_cons,decide_eq_false nz] at pc
    obtain ⟨d,pd,gd⟩ := pc.edit (op := op1ee8 h.wide) 0x1eea 1
      ((dword c 1 ^^^ dword c 1).setWidth 64) (pinned1ee8 h.wide) pc.ip rfl rfl
    rw [BitVec.xor_self] at gd
    obtain ⟨u,pu,gu⟩ := pd.edit (op := op1eea h.wide) 0x1eec 2 ((dword d 0).setWidth 64)
      (pinned1eea h.wide) pd.ip rfl rfl
    have lo : octet u 2 = x.toBitVec := by
      rw [octet,gu]
      change ((dword d 0).setWidth 64).setWidth 8 = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide),dword,
        BitVec.setWidth_setWidth_of_le _ (by decide),gd,gc,gb,ga]
      exact byte
    have l : CStringAt u (left u) xs := by
      have addr : left u = gpr s 12 + 1 := by
        rw [left,gu,gd,gc,gb,ga]
        change gpr s 13 + 0#64 + 2 = _
        rw [BitVec.add_zero,← prev,BitVec.add_assoc]; rfl
      rw [addr]; exact cNext lhs pu.mem
    have r : CStringAt u (right u) (literal "application/json") := by
      have addr : right u = gpr s 15 := by
        rw [right,gu,gd,gc,gb,ga]; exact BitVec.zero_add _
      rw [addr]; exact cMove rhs pu.mem
    obtain ⟨w,result⟩ := loop probe nextByte pu.toAt lo nz l r
    have k : Keep s u [1,2,6,7] := by
      intro j off
      rw [gu,gd,gc,gb,ga]; simp at off; simp [setReg,off]
    have res := result.before pu k
    rcases res.2 with ⟨p,ne⟩|⟨p,rest,str,eq,_⟩
    · exact ⟨w,res.1,.inl ⟨p,ne⟩⟩
    obtain ⟨t,pt,kt,rt⟩ := terminal p.toAt str
    exact ⟨t,fun j off => (kt j off).trans (res.1 j off),.inr ⟨p.join pt,rest,rt,eq,.inl rfl⟩⟩

theorem endTest (h : At s 0x1f13) (rhs : CStringAt s (gpr s 1) ys) :
    ∃ t, ProtectedPath s t (if equal [] ys then 0x202f else 0x1f1c) ∧ Keep s t [1,2,6,7] := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1f13 h.wide) 0x1f16
    (pinned1f13 h.wide) ⟨h.ip,(cByte rhs).1⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1f16 h.wide) 0x202f 0x1f1c 4
    (pinned1f16 h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external (gpr s 1+0) 8) 0 :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,(cByte rhs).2,byteEq] at pt
  simp only [decide_eq_true_eq,nilTest rhs] at pt
  exact ⟨t,pt,fun j _ => congrFun (gt.trans ga) j⟩

end JsonPlain

namespace JsonSpaced

private theorem fold (h : At s 0x1f25) (b : octet s 0 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x1f34 ∧ Keep s t [0,2,6] ∧ dword t 6 = sx (lower x) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1f25 h.wide) 0x1f28 0
    (((octet s 0).signExtend 32).setWidth 64) (pinned1f25 h.wide) h.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1f28 h.wide) 0x1f2b 2
    (((gpr a 0 + (-65#64)).setWidth 32).setWidth 64) (pinned1f28 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1f2b h.wide) 0x1f2e 6
    (((gpr c 0 + 32).setWidth 32).setWidth 64) (pinned1f2b h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op1f2e h.wide) 0x1f31
    (pinned1f2e h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op1f31 h.wide) 0x1f34 6
    ((if cond e 3 then dword e 0 else dword e 6).setWidth 64) (pinned1f31 h.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 2) 26 := sameFlags flags.flags
  have aa : gpr a 0 = (sx x).setWidth 64 := by rw [ga,b]; rfl
  have cc : gpr c 0 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 2 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact Http.Cpu.low32 _
  have eax : dword e 0 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 0).setWidth 32 = _
    rw [cc,Http.Cpu.low32]
  have edx : dword e 6 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact Http.Cpu.low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · rw [dword,gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,eax,edx]
    exact (Http.Cpu.low32 _).trans (lowerExact x)

private def left (s : Slot.CPU) := gpr s 13 + gpr s 1 + 2
private def right (s : Slot.CPU) := gpr s 1 + gpr s 3

private theorem probe : Cmp 0x1f25 0x1f3c 0x1f54 0 [0,1,2,6]
    left right := by
  intro s x ys h byte rhs
  obtain ⟨a,pa,ka,val⟩ := fold h byte
  have equalAddr : gpr a 1 + (gpr a 3 <<< (0 : Nat)) + 0 = right s + 0 := by
    rw [BitVec.shiftLeft_zero,ka 1 (by decide),ka 3 (by decide)]; rfl
  have src := (cByte rhs).1.of_external_eq pa.mem
  rw [← equalAddr] at src
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1f34 h.wide) 0x1f38 0
    (((memLoad a.external (gpr a 1 + (gpr a 3 <<< (0 : Nat)) + 0) 8).signExtend 32).setWidth 64)
    (pinned1f34 h.wide) ⟨pa.ip,src⟩ rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1f38 h.wide) 0x1f3a
    (pinned1f38 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1f3a h.wide) 0x1f54 0x1f3c 5
    (pinned1f3a h.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 6) (dword c 0) := sameFlags e.flags
  have l : dword c 6 = sx (lower x) := by rw [dword,gc]; exact val
  have r : dword c 0 = sx (ys.headD 0) := by
    rw [dword,gc,equalAddr,pa.mem,(cByte rhs).2]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,l,r,upperMismatch] at pt
  have k : Keep s t [0,2,6] := by
    intro j off
    rw [gt,gd,gc]; simp at off; simp [setReg,off]
    apply ka; simp [off]
  refine ⟨t,pt,fun j off => k j (by simp at off; simp [off]),?_,?_⟩
  · rw [left,left,k 13 (by decide),k 1 (by decide)]
  · rw [right,right,k 1 (by decide),k 3 (by decide)]

private theorem nextByte : Next 0x1f3c 0x1f48 0x1f25 0 [0,1,2,6]
    left right := by
  intro s xs h lhs
  have addr : gpr s 13 + (gpr s 1 <<< (0 : Nat)) + 2 = left s+0 := by
    rw [BitVec.shiftLeft_zero]; exact (BitVec.add_zero _).symm
  have read := (cByte lhs).1
  rw [← addr] at read
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1f3c h.wide) 0x1f41 0
    (mergeGPR 8 (memLoad s.external (gpr s 13 + (gpr s 1 <<< (0 : Nat)) + 2) 8) (gpr s 0))
    (pinned1f3c h.wide) ⟨h.ip,read⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1f41 h.wide) 0x1f44 1
    (gpr a 1 + 1) (pinned1f41 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1f44 h.wide) 0x1f46
    (pinned1f44 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1f46 h.wide) 0x1f25 0x1f48 5
    (pinned1f46 h.wide) pd.ip rfl rfl
  have byte : octet c 0 = (xs.headD 0).toBitVec := by
    rw [octet,gc,ga,addr,(cByte lhs).2]; exact narrow _ _
  have zf : (CoreTransfer.status d).ZF = ((octet c 0 &&& octet c 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self,byte,byteEq] at pt
  have site : (if !decide (xs.headD 0 = 0) then 0x1f25 else 0x1f48 : Nat) =
      (if xs.headD 0 = 0 then 0x1f48 else 0x1f25) := by simp
  rw [site] at pt
  refine ⟨t,pt,?_,by rw [octet,gt,gd]; exact byte,?_,?_⟩
  · intro j off
    rw [gt,gd,gc,ga]; simp at off; simp [setReg,off]
  · rw [left,left,gt,gd,gc,ga]
    change gpr s 13 + (gpr s 1 + 1) + 2 = _
    simp only [BitVec.add_assoc]; rfl
  · rw [right,right,gt,gd,gc,ga]
    change gpr s 1 + 1 + gpr s 3 = _
    rw [BitVec.add_assoc,BitVec.add_comm 1,← BitVec.add_assoc]

private theorem terminal (h : At s 0x1f48) (str : CStringAt s (right s) ys) :
    ∃ t, ProtectedPath s t 0x1f4b ∧ Keep s t [0,1,2,6] ∧ CStringAt t (gpr t 1) ys := by
  obtain ⟨t,pt,gt⟩ := (ProtectedPath.start h).edit (op := op1f48 h.wide) 0x1f4b 1 (gpr s 1 + gpr s 3)
    (pinned1f48 h.wide) h.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt]; exact cMove str pt.mem⟩
  intro j off
  rw [gt]; simp at off; simp [setReg,off]

theorem run (h : At s 0x1f1c) (byte : octet s 0 = (xs.headD 0).toBitVec)
    (prev : gpr s 13+1 = gpr s 12) (lhs : CStringAt s (gpr s 12) xs)
    (rhs : CStringAt s (gpr s 3) (literal "application/json; charset=utf-8")) :
    ∃ t, ResultCert s t 0x1f4b 0x1f54 [0,1,2,6] (fun u => gpr u 1) xs (literal "application/json; charset=utf-8") := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1f1c h.wide) 0x1f1f 1 (gpr s 3)
    (pinned1f1c h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1f1f h.wide) 0x1f21 (pinned1f1f h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1f21 h.wide) 0x1f4b 0x1f23 4
    (pinned1f21 h.wide) pb.ip rfl rfl
  have zf : (CoreTransfer.status b).ZF = ((octet a 0 &&& octet a 0) == 0) := e.flags.2.2.2.1
  have al : octet a 0 = (xs.headD 0).toBitVec := by rw [octet,ga]; exact byte
  rw [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,al,byteEq] at pc
  cases xs with
  | nil =>
    have src : CStringAt c (gpr c 1) (literal "application/json; charset=utf-8") := by
      rw [gc,gb,ga]; exact cMove rhs pc.mem
    refine ⟨c,?_,.inr ⟨pc,_,src,rfl,.inl rfl⟩⟩
    intro j off
    rw [gc,gb,ga]; simp at off; simp [setReg,off]
  | cons x xs =>
    have nz : x ≠ 0 := fun e => lhs.clean (List.mem_cons.mpr (.inl e.symm))
    rw [List.headD_cons,decide_eq_false nz] at pc
    obtain ⟨d,pd,gd⟩ := pc.edit (op := op1f23 h.wide) 0x1f25 1
      ((dword c 1 ^^^ dword c 1).setWidth 64) (pinned1f23 h.wide) pc.ip rfl rfl
    rw [BitVec.xor_self] at gd
    have lo : octet d 0 = x.toBitVec := by rw [octet,gd,gc,gb,ga]; exact byte
    have l : CStringAt d (left d) xs := by
      have addr : left d = gpr s 12 + 1 := by
        rw [left,gd,gc,gb,ga]
        change gpr s 13 + 0#64 + 2 = _
        rw [BitVec.add_zero,← prev,BitVec.add_assoc]; rfl
      rw [addr]; exact cNext lhs pd.mem
    have r : CStringAt d (right d) (literal "application/json; charset=utf-8") := by
      have addr : right d = gpr s 3 := by
        rw [right,gd,gc,gb,ga]; exact BitVec.zero_add _
      rw [addr]; exact cMove rhs pd.mem
    obtain ⟨w,result⟩ := loop probe nextByte pd.toAt lo nz l r
    have k : Keep s d [0,1,2,6] := by
      intro j off
      rw [gd,gc,gb,ga]; simp at off; simp [setReg,off]
    have res := result.before pd k
    rcases res.2 with ⟨p,ne⟩|⟨p,rest,str,eq,_⟩
    · exact ⟨w,res.1,.inl ⟨p,ne⟩⟩
    obtain ⟨t,pt,kt,rt⟩ := terminal p.toAt str
    exact ⟨t,fun j off => (kt j off).trans (res.1 j off),.inr ⟨p.join pt,rest,rt,eq,.inl rfl⟩⟩

theorem endTest (h : At s 0x1f4b) (rhs : CStringAt s (gpr s 1) ys) :
    ∃ t, ProtectedPath s t (if equal [] ys then 0x202f else 0x1f54) ∧ Keep s t [0,1,2,6] := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1f4b h.wide) 0x1f4e
    (pinned1f4b h.wide) ⟨h.ip,(cByte rhs).1⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1f4e h.wide) 0x202f 0x1f54 4
    (pinned1f4e h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external (gpr s 1+0) 8) 0 :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,(cByte rhs).2,byteEq] at pt
  simp only [decide_eq_true_eq,nilTest rhs] at pt
  exact ⟨t,pt,fun j _ => congrFun (gt.trans ga) j⟩

end JsonSpaced

namespace Chunked

private theorem fold (h : At s 0x1fd9) (b : octet s 1 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x1fe8 ∧ Keep s t [1,2,6] ∧ dword t 6 = sx (lower x) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1fd9 h.wide) 0x1fdc 1
    (((octet s 1).signExtend 32).setWidth 64) (pinned1fd9 h.wide) h.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op1fdc h.wide) 0x1fdf 2
    (((gpr a 1 + (-65#64)).setWidth 32).setWidth 64) (pinned1fdc h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1fdf h.wide) 0x1fe2 6
    (((gpr c 1 + 32).setWidth 32).setWidth 64) (pinned1fdf h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op1fe2 h.wide) 0x1fe5
    (pinned1fe2 h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op1fe5 h.wide) 0x1fe8 6
    ((if cond e 3 then dword e 1 else dword e 6).setWidth 64) (pinned1fe5 h.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 2) 26 := sameFlags flags.flags
  have aa : gpr a 1 = (sx x).setWidth 64 := by rw [ga,b]; rfl
  have cc : gpr c 1 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 2 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact Http.Cpu.low32 _
  have eax : dword e 1 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 1).setWidth 32 = _
    rw [cc,Http.Cpu.low32]
  have edx : dword e 6 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact Http.Cpu.low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · rw [dword,gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,eax,edx]
    exact (Http.Cpu.low32 _).trans (lowerExact x)

private def left (s : Slot.CPU) := gpr s 13 + gpr s 0 + 2
private def right (s : Slot.CPU) := gpr s 0 + pcAt 0x27225

private theorem probe : Cmp 0x1fd9 0x1ffb 0x2161 1 [0,1,2,6]
    left right := by
  intro s x ys h byte rhs
  obtain ⟨a,pa,ka,val⟩ := fold h byte
  obtain ⟨v,pv,gv⟩ := pa.edit (op := op1fe8 h.wide) 0x1fef 1 (pcAt 0x27225)
    (pinned1fe8 h.wide) pa.ip rfl rfl
  have equalAddr : gpr v 0 + (gpr v 1 <<< (0 : Nat)) + 0 = right s + 0 := by
    rw [BitVec.shiftLeft_zero,gv,right]
    change gpr a 0 + pcAt 0x27225 + 0 = _
    rw [ka 0 (by decide)]
  have src := (cByte rhs).1.of_external_eq pv.mem
  rw [← equalAddr] at src
  obtain ⟨c,pc,gc⟩ := pv.edit (op := op1fef h.wide) 0x1ff3 1
    (((memLoad v.external (gpr v 0 + (gpr v 1 <<< (0 : Nat)) + 0) 8).signExtend 32).setWidth 64)
    (pinned1fef h.wide) ⟨pv.ip,src⟩ rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op1ff3 h.wide) 0x1ff5
    (pinned1ff3 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op1ff5 h.wide) 0x2161 0x1ffb 5
    (pinned1ff5 h.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 6) (dword c 1) := sameFlags e.flags
  have l : dword c 6 = sx (lower x) := by rw [dword,gc,gv]; exact val
  have r : dword c 1 = sx (ys.headD 0) := by
    rw [dword,gc,equalAddr,pv.mem,(cByte rhs).2]; exact Http.Cpu.low32 _
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,l,r,upperMismatch] at pt
  have k : Keep s t [1,2,6] := by
    intro j off
    rw [gt,gd,gc,gv]; simp at off; simp [setReg,off]
    apply ka; simp [off]
  refine ⟨t,pt,fun j off => k j (by simp at off; simp [off]),?_,?_⟩
  · rw [left,left,k 13 (by decide),k 0 (by decide)]
  · rw [right,right,k 0 (by decide)]

private theorem nextByte : Next 0x1ffb 0x2007 0x1fd9 1 [0,1,2,6]
    left right := by
  intro s xs h lhs
  have addr : gpr s 13 + (gpr s 0 <<< (0 : Nat)) + 2 = left s+0 := by
    rw [BitVec.shiftLeft_zero]; exact (BitVec.add_zero _).symm
  have read := (cByte lhs).1
  rw [← addr] at read
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1ffb h.wide) 0x2000 1
    (mergeGPR 8 (memLoad s.external (gpr s 13 + (gpr s 0 <<< (0 : Nat)) + 2) 8) (gpr s 1))
    (pinned1ffb h.wide) ⟨h.ip,read⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op2000 h.wide) 0x2003 0
    (gpr a 0 + 1) (pinned2000 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op2003 h.wide) 0x2005
    (pinned2003 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op2005 h.wide) 0x1fd9 0x2007 5
    (pinned2005 h.wide) pd.ip rfl rfl
  have byte : octet c 1 = (xs.headD 0).toBitVec := by
    rw [octet,gc,ga,addr,(cByte lhs).2]; exact narrow _ _
  have zf : (CoreTransfer.status d).ZF = ((octet c 1 &&& octet c 1) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self,byte,byteEq] at pt
  have site : (if !decide (xs.headD 0 = 0) then 0x1fd9 else 0x2007 : Nat) =
      (if xs.headD 0 = 0 then 0x2007 else 0x1fd9) := by simp
  rw [site] at pt
  refine ⟨t,pt,?_,by rw [octet,gt,gd]; exact byte,?_,?_⟩
  · intro j off
    rw [gt,gd,gc,ga]; simp at off; simp [setReg,off]
  · rw [left,left,gt,gd,gc,ga]
    change gpr s 13 + (gpr s 0 + 1) + 2 = _
    simp only [BitVec.add_assoc]; rfl
  · rw [right,right,gt,gd,gc,ga]
    change gpr s 0 + 1 + pcAt 0x27225 = _
    rw [BitVec.add_assoc,BitVec.add_comm 1,← BitVec.add_assoc]

private theorem terminal (h : At s 0x2007) (str : CStringAt s (right s) ys) :
    ∃ t, ProtectedPath s t 0x2011 ∧ Keep s t [0,1,2,6] ∧ CStringAt t (gpr t 0) ys ∧
      gpr t 0 = right s := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2007 h.wide) 0x200e 1 (pcAt 0x27225)
    (pinned2007 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op200e h.wide) 0x2011 0 (gpr a 0 + gpr a 1)
    (pinned200e h.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,ga]; exact cMove str pt.mem,by rw [gt,ga]; rfl⟩
  intro j off
  rw [gt,ga]; simp at off; simp [setReg,off]

theorem run (h : At s 0x1fcc) (byte : octet s 1 = (xs.headD 0).toBitVec)
    (prev : gpr s 13+1 = gpr s 12) (lhs : CStringAt s (gpr s 12) xs)
    (rhs : CStringAt s (pcAt 0x27225) (literal "chunked")) :
    ∃ t, ResultCert s t 0x2011 0x2161 [0,1,2,6] (fun u => gpr u 0) xs (literal "chunked") Secure.globalEnd := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1fcc h.wide) 0x1fd3 0 (pcAt 0x27225)
    (pinned1fcc h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1fd3 h.wide) 0x1fd5 (pinned1fd3 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1fd5 h.wide) 0x2011 0x1fd7 4
    (pinned1fd5 h.wide) pb.ip rfl rfl
  have zf : (CoreTransfer.status b).ZF = ((octet a 1 &&& octet a 1) == 0) := e.flags.2.2.2.1
  have al : octet a 1 = (xs.headD 0).toBitVec := by rw [octet,ga]; exact byte
  rw [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,al,byteEq] at pc
  cases xs with
  | nil =>
    have src : CStringAt c (gpr c 0) (literal "chunked") := by
      rw [gc,gb,ga]; exact cMove rhs pc.mem
    refine ⟨c,?_,.inr ⟨pc,_,src,rfl,.inr (by dsimp only; rw [gc,gb,ga]; change (pcAt 0x27225).toNat + 7 < Secure.globalEnd; decide)⟩⟩
    intro j off
    rw [gc,gb,ga]; simp at off; simp [setReg,off]
  | cons x xs =>
    have nz : x ≠ 0 := fun e => lhs.clean (List.mem_cons.mpr (.inl e.symm))
    rw [List.headD_cons,decide_eq_false nz] at pc
    obtain ⟨d,pd,gd⟩ := pc.edit (op := op1fd7 h.wide) 0x1fd9 0
      ((dword c 0 ^^^ dword c 0).setWidth 64) (pinned1fd7 h.wide) pc.ip rfl rfl
    rw [BitVec.xor_self] at gd
    have lo : octet d 1 = x.toBitVec := by rw [octet,gd,gc,gb,ga]; exact byte
    have l : CStringAt d (left d) xs := by
      have addr : left d = gpr s 12 + 1 := by
        rw [left,gd,gc,gb,ga]
        change gpr s 13 + 0#64 + 2 = _
        rw [BitVec.add_zero,← prev,BitVec.add_assoc]; rfl
      rw [addr]; exact cNext lhs pd.mem
    have r : CStringAt d (right d) (literal "chunked") := by
      have addr : right d = pcAt 0x27225 := by
        rw [right,gd,gc,gb,ga]; exact BitVec.zero_add _
      rw [addr]; exact cMove rhs pd.mem
    obtain ⟨w,result⟩ := loop probe nextByte pd.toAt lo nz l r Secure.globalEnd (by
      have addr : right d = pcAt 0x27225 := by
        rw [right,gd,gc,gb,ga]; exact BitVec.zero_add _
      rw [addr]; decide)
    have k : Keep s d [0,1,2,6] := by
      intro j off
      rw [gd,gc,gb,ga]; simp at off; simp [setReg,off]
    have res := result.before pd k
    rcases res.2 with ⟨p,ne⟩|⟨p,rest,str,eq,bound⟩
    · exact ⟨w,res.1,.inl ⟨p,ne⟩⟩
    obtain ⟨t,pt,kt,rt,addr⟩ := terminal p.toAt str
    exact ⟨t,fun j off => (kt j off).trans (res.1 j off),.inr ⟨p.join pt,rest,rt,eq,
      by dsimp only; rw [addr]; exact bound⟩⟩

end Chunked

end FieldCmp

variable {name value tail : Bytes} {i j k n : Nat} {h : Fields} {env : Origin}

structure RouteCert (s t : Slot.CPU) (j : Nat) : Prop extends ProtectedPath s t j where
  preserved : ∀ r ∈ ([4,5,12,13,15] : List Reg), gpr t r = gpr s r
  second : gpr t 3 = gpr s 14

theorem RouteCert.later (a : RouteCert s t i) (p : ProtectedPath t u j) {mask : List Reg} (b : Keep t u mask)
    (ok : ∀ r ∈ ([3,4,5,12,13,15] : List Reg), r ∉ mask := by decide) : RouteCert s u j :=
  ⟨a.toProtectedPath.join p,fun r m => (b r (ok r (List.mem_cons_of_mem _ m))).trans (a.preserved r m),
    (b 3 (ok 3 (by decide))).trans a.second⟩

theorem routeCert (q : FrameAt s 0x1d51) (lhs : CStringAt s lineBuf (x::xs)) :
    ∃ t, RouteCert s t (fieldPC (x::xs)) := by
  have h := q.point.here
  have read := (cByte lhs).1
  have val := (cByte lhs).2
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1d51 h.wide) 0x1d57 0
    (mergeGPR 8 (memLoad s.external (lineBuf+0) 8) (gpr s 0))
    (pinned1d51 h.wide) ⟨h.ip,read⟩ rfl rfl
  have byte : octet a 0 = x.toBitVec := by rw [octet,ga,val]; exact narrow _ _
  obtain ⟨b,pb,kb,right⟩ := FieldCmp.TypeName.run pa.toAt byte (cMove lhs pa.mem)
    (cMove (q.ro.string ref2776b (by decide)) pa.mem)
  have save : RouteCert s b (if equal (x::xs) (literal "content-type") then 0x1ed3 else 0x1da6) := by
    refine ⟨pa.join pb,?_,by rw [right,ga]; rfl⟩
    intro j m
    have off := (show ∀ j ∈ ([4,5,12,13,15] : List Reg),
      j ∉ ([1,2,3,6,7,8] : List Reg) ∧ j ≠ 0 by decide) j m
    rw [kb j off.1,ga,setReg,ite_eq_right off.2]
  unfold fieldPC
  cases first : equal (x::xs) (literal "content-type") with
  | true => rw [first] at save; exact ⟨b,save⟩
  | false =>
    rw [first] at save
    have byteB : octet b 0 = x.toBitVec := by rw [octet,kb 0 (by decide)]; exact byte
    obtain ⟨c,pc,kc⟩ := FieldCmp.LengthName.run save.toAt byteB (cMove lhs save.mem)
      (cMove (q.ro.string ref27483 (by decide)) save.mem)
    have r := save.later pc kc
    cases second : equal (x::xs) (literal "content-length") with
    | true => rw [second] at r; exact ⟨c,r⟩
    | false =>
      rw [second] at r
      have byteC : octet c 0 = x.toBitVec := by rw [octet,kc 0 (by decide)]; exact byteB
      obtain ⟨d,pd,kd⟩ := FieldCmp.TransferName.run r.toAt byteC (cMove lhs r.mem)
        (cMove (q.ro.string ref27552 (by decide)) r.mem)
      have v := r.later pd kd
      cases third : equal (x::xs) (literal "transfer-encoding") with
      | true => rw [third] at v; exact ⟨d,v⟩
      | false =>
        rw [third] at v
        have byteD : octet d 0 = x.toBitVec := by rw [octet,kd 0 (by decide)]; exact byteC
        obtain ⟨t,pt,kt⟩ := FieldCmp.EncodingName.run v.toAt byteD (cMove lhs v.mem)
          (cMove (q.ro.string ref271f3 (by decide)) v.mem)
        exact ⟨t,v.later pt kt⟩

structure SelectedCert (env : Origin) (s t : Slot.CPU) (n : Nat) (h : Fields)
    (xs ys : Bytes) (k : Nat) (name value : Bytes) : Prop where
  step : Fragment env s t (fieldPC name) []
  ready : ReadyField t n h name value
  split : splitField xs = some (name,value)
  ahead : ReadAhead t ys
  count : metaCount t = k

theorem finishRouteCert (a : HeaderTop s n h) (v : ValidNameCert s t xs name tail)
    (step : TextStepCert t u 0x1d51) (first : gpr u 15 = gpr t 3) (second : gpr u 14 = gpr t 14)
    (prev : gpr u 13 + 1 = gpr u 12) (text : ValueAt u (gpr u 12) name (trimField tail))
    (data : LineData s xs ys k) : ∃ z, SelectedCert env s z n h xs ys k name (trimField tail) := by
  have nonempty := splitNonempty v.split
  cases name with
  | nil => contradiction
  | cons x rem =>
    obtain ⟨z,r⟩ := routeCert step.here text.nameData
    have p := TextStepCert.fromLocal
      (LocalPath.path step.here r.toProtectedPath (r.preserved 4 (by decide)) (r.preserved 5 (by decide)))
    have run := step.then p
    obtain ⟨slots,index⟩ := a.saved v.saved
    have ptr : Pointers z := ⟨by rw [r.preserved 15 (by decide),first,v.other,a.ptr.first],
      by rw [r.second,second,v.ptr,a.ptr.second]⟩
    have pending : Pending z n h :=
      ⟨slots.move v.step.here run.delta.change (Nat.le_refl _) run.bp,
        (v.step.here.slot run.delta.change (Nat.le_refl _) run.bp 68).1.trans index,ptr,a.valid⟩
    exact ⟨z,(v.step.step (env := env)).after run.step,
      ⟨pending,by rw [r.preserved 12 (by decide)]; exact text.same r.mem,
        by rw [r.preserved 13 (by decide),r.preserved 12 (by decide),prev]⟩,
      v.split,run.ahead (v.step.ahead data.ahead),run.count.trans (v.step.count.trans data.count)⟩

theorem prepareFieldCert (q : FrameAt s 0x1c76)
    (a : HeaderTop s n h) (line : LineData s xs ys k) :
    ∃ t, (Fragment env s t 0x2161 [] ∧ splitField xs = none) ∨
      ∃ name value, SelectedCert env s t n h xs ys k name value := by
  obtain ⟨u,r⟩ := headerNameCert q line
  rcases r with ⟨p,bad⟩|⟨name,tail,valid⟩
  · exact ⟨u,.inl ⟨p.step,bad⟩⟩
  have data := valid.step.line line
  rw [valid.eq] at data
  obtain ⟨v,split,gv,both⟩ := splitLineCert valid.step.here valid.colon data
  obtain ⟨w,tw,first,second,prev,values⟩ := trimCert split.here both
  obtain ⟨t,result⟩ := finishRouteCert (env := env) a valid (split.then tw)
    (by rw [first,gv]) (by rw [second,gv]) prev values line
  exact ⟨t,.inr ⟨_,_,result⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
