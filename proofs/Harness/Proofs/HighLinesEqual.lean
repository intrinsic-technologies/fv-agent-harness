import Harness.Proofs.HighLinesGuard
import Harness.Proofs.HighLinesSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath ProtectedWalk CertStep CertWalk SafeReturn)
open Transport.HighLines (CheckedPath SafePC ReturnPath fixedStep returnStep stackStep)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

section
open ToolsArgs (CStringAt)
open Ulib (cMove cNext cByte)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {x : UInt8} {ys : Bytes}

private theorem lowerMachine (h : At s 0x226e) (b : octet s 0 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x227d ∧ Keep s t [0,1,2] ∧ dword t 2 = sx (lower x) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op226e h.wide) 0x2271 0
    (((octet s 0).signExtend 32).setWidth 64) (pinned226e h.wide) h.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op2271 h.wide) 0x2274 1
    (((gpr a 0 + (-65#64)).setWidth 32).setWidth 64) (pinned2271 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op2274 h.wide) 0x2277 2
    (((gpr c 0 + 32).setWidth 32).setWidth 64) (pinned2274 h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op2277 h.wide) 0x227a
    (pinned2277 h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op227a h.wide) 0x227d 2
    ((if cond e 3 then dword e 0 else dword e 2).setWidth 64) (pinned227a h.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 1) 26 := sameFlags flags.flags
  have aa : gpr a 0 = (sx x).setWidth 64 := by rw [ga,b]; rfl
  have cc : gpr c 0 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 1 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact low32 _
  have eax : dword e 0 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 0).setWidth 32 = _
    rw [cc,low32]
  have edx : dword e 2 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · rw [dword,gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,eax,edx]
    exact (low32 _).trans (lowerExact x)

variable [DataModel σ]

private theorem equalCompare (h : At s 0x226e) (b : octet s 0 = x.toBitVec)
    (right : CStringAt s (gpr s 6) ys) :
    ∃ t, ProtectedPath s t (if lower x = ys.headD 0 then 0x2284 else 0x229a) ∧
      Keep s t [0,1,2] := by
  obtain ⟨a,pa,ka,byte⟩ := lowerMachine h b
  have src : CStringAt a (gpr a 6) ys := by
    rw [ka 6 (by decide)]; exact cMove right pa.mem
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op227d h.wide) 0x2280 0
    (((memLoad a.external (gpr a 6 + 0) 8).signExtend 32).setWidth 64)
    (pinned227d h.wide) ⟨pa.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op2280 h.wide) 0x2282
    (pinned2280 h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op2282 h.wide) 0x229a 0x2284 5
    (pinned2282 h.wide) pd.ip rfl rfl
  have f : CoreTransfer.status d = cmpSpec (dword c 2) (dword c 0) := sameFlags e.flags
  have lhs : dword c 2 = sx (lower x) := by rw [dword,gc]; exact byte
  have rhs : dword c 0 = sx (ys.headD 0) := by rw [dword,gc,(cByte src).2]; exact low32 _
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,lhs,rhs] at pt
  refine ⟨t,?_,?_⟩
  · by_cases ok : lower x = ys.headD 0
    · have eq := (sxEqual ..).mpr ok
      rw [eq,BEq.rfl] at pt
      rw [ite_eq_left ok]
      exact pt
    · have ne := mt (sxEqual (lower x) (ys.headD 0)).mp ok
      rw [beq_eq_false_iff_ne.mpr ne] at pt
      rw [ite_eq_right ok]
      exact pt
  · intro j off
    have ne : j ≠ 0 := fun e => off (List.mem_cons.mpr (.inl e))
    rw [gt,gd,gc,setReg,ite_eq_right ne]
    exact ka _ off

end

section
open ToolsArgs (CStringAt)
open Ulib (cMove cNext cByte byteEq)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {i j : Nat}
    {x : UInt8} {xs ys : Bytes} {ra : Word}

private structure Scan (s t : X86.State σ) (i : Nat) : Prop extends ProtectedPath s t i where
  rsp : stackPtr t = stackPtr s
  kept : Kept s t

private theorem scanStep (p : ProtectedPath s t i)
    (keep : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 6 → r ≠ 7 → gpr t r = gpr s r) :
    Scan s t i := by
  refine ⟨p,keep 4 (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  intro r hr
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with e|e|e|e|e|e <;> subst r <;> apply keep <;> decide

private theorem Scan.join (p : Scan s t i) (q : Scan t u j) : Scan s u j :=
  ⟨p.toProtectedPath.join q.toProtectedPath,q.rsp.trans p.rsp,thenKept p.kept q.kept⟩

private def MatchResult (s : X86.State σ) (xs ys : Bytes) :=
  ∃ t, Scan s t 0x229c ∧ gpr t 0 = boolWord (equal xs ys)

private theorem Scan.next (h : Scan s t i) (k : MatchResult t xs ys) : MatchResult s xs ys := by
  obtain ⟨u,p,r⟩ := k
  exact ⟨u,h.join p,r⟩

private theorem mismatch (h : At s 0x229a) (ne : lower x ≠ ys.headD 0) :
    MatchResult s (x::xs) ys := by
  obtain ⟨t,p,g⟩ := (ProtectedPath.start h).edit (op := op229a h.wide) 0x229c 0
    ((dword s 0 ^^^ dword s 0).setWidth 64) (pinned229a h.wide) h.ip rfl rfl
  have diff : (x::xs).map lower ≠ ys := by
    intro eq
    rw [← eq] at ne
    exact ne rfl
  refine ⟨t,scanStep p (by intro r n _ _ _ _; rw [g,setReg,ite_eq_right n]),?_⟩
  rw [equal,beq_eq_false_iff_ne.mpr diff,g,BitVec.xor_self]
  rfl

variable [DataModel σ]

private theorem equalRead (h : At s 0x2265) (left : CStringAt s (gpr s 7) xs) :
    ∃ t, Scan s t (if xs.headD 0 = 0 then 0x2290 else 0x226b) ∧
      octet t 0 = (xs.headD 0).toBitVec ∧ gpr t 7 = gpr s 7 ∧ gpr t 6 = gpr s 6 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2265 h.wide) 0x2267 0
    (mergeGPR 8 (memLoad s.external (gpr s 7 + 0) 8) (gpr s 0))
    (pinned2265 h.wide) ⟨h.ip,(cByte left).1⟩ rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op2267 h.wide) 0x2269
    (pinned2267 h.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op2269 h.wide) 0x2290 0x226b 4
    (pinned2269 h.wide) pb.ip rfl rfl
  have byte : octet a 0 = (xs.headD 0).toBitVec := by
    rw [octet,ga,(cByte left).2]; exact narrow _ _
  have zf : (CoreTransfer.status b).ZF = ((octet a 0 &&& octet a 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,byte,byteEq] at pt
  simp only [decide_eq_true_eq] at pt
  refine ⟨t,scanStep pt ?_,by rw [octet,gt,gb]; exact byte,by rw [gt,gb,ga]; rfl,
    by rw [gt,gb,ga]; rfl⟩
  intro r n _ _ _ _
  rw [gt,gb,ga,setReg,ite_eq_right n]

private theorem equalNext (h : At s 0x2284) (left : CStringAt s (gpr s 7) xs) :
    ∃ t, Scan s t (if xs.headD 0 = 0 then 0x2290 else 0x226e) ∧
      octet t 0 = (xs.headD 0).toBitVec ∧ gpr t 7 = gpr s 7 + 1 ∧ gpr t 6 = gpr s 6 + 1 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2284 h.wide) 0x2287 6
    (gpr s 6 + 1) (pinned2284 h.wide) h.ip rfl rfl
  have lhs : CStringAt a (gpr a 7) xs := by rw [ga]; exact cMove left pa.mem
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op2287 h.wide) 0x2289 0
    (mergeGPR 8 (memLoad a.external (gpr a 7 + 0) 8) (gpr a 0))
    (pinned2287 h.wide) ⟨pa.ip,(cByte lhs).1⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op2289 h.wide) 0x228c 7
    (gpr b 7 + 1) (pinned2289 h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op228c h.wide) 0x228e
    (pinned228c h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op228e h.wide) 0x226e 0x2290 5
    (pinned228e h.wide) pd.ip rfl rfl
  have byte : octet c 0 = (xs.headD 0).toBitVec := by
    rw [octet,gc,gb,(cByte lhs).2]; exact narrow _ _
  have zf : (CoreTransfer.status d).ZF = ((octet c 0 &&& octet c 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,zf,BitVec.and_self,byte,byteEq] at pt
  have endPC : (if !decide (xs.headD 0 = 0) then 0x226e else 0x2290 : Nat) =
      (if xs.headD 0 = 0 then 0x2290 else 0x226e) := by
    simp
  rw [endPC] at pt
  refine ⟨t,scanStep pt ?_,by rw [octet,gt,gd]; exact byte,
    by rw [gt,gd,gc,gb,ga]; rfl,by rw [gt,gd,gc,gb,ga]; rfl⟩
  intro r n _ _ m k
  rw [gt,gd,gc,gb,ga]
  simp only [setReg,ite_eq_right n,ite_eq_right m,ite_eq_right k]

variable [StackModel σ]

private theorem equalEnd (h : At s 0x2290) (right : CStringAt s (gpr s 6) ys) :
    MatchResult s [] ys := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op2290 h.wide) 0x2292 0
    ((dword s 0 ^^^ dword s 0).setWidth 64) (pinned2290 h.wide) h.ip rfl rfl
  have rhs : CStringAt a (gpr a 6) ys := by rw [ga]; exact cMove right pa.mem
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op2292 h.wide) 0x2295
    (pinned2292 h.wide) ⟨pa.ip,(cByte rhs).1⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op2295 h.wide) 0x2298 0
    (mergeGPR 8 (if cond b 4 then 1 else 0) (gpr b 0)) (pinned2295 h.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pc.plain (op := op2298 h.wide) 0x229c
    (pinned2298 h.wide) pc.ip rfl rfl
  have flags : CoreTransfer.status b = cmpSpec (memLoad a.external (gpr a 6+0) 8) 0 :=
    sameFlags e.flags
  have zero : gpr b 0 = 0 := by rw [gb,ga,BitVec.xor_self]; rfl
  have test : cond b 4 = decide (ys.headD 0 = 0) := by
    rw [CoreTransfer.cond,condHolds_4,flags,cmpSpec_ZF,(cByte rhs).2,byteEq]
  refine ⟨t,scanStep pt ?_,?_⟩
  · intro r n _ _ _ _
    rw [gt,gc,gb,ga]
    simp only [setReg,ite_eq_right n]
  · rw [gt,gc,test,zero]
    cases ys with
    | nil => rfl
    | cons y ys =>
      have nz : y ≠ 0 := fun e => right.clean (List.mem_cons.mpr (.inl e.symm))
      rw [List.headD_cons,decide_eq_false nz]
      rfl

omit [Bindings] in
private theorem equalCons (x : UInt8) (xs ys : Bytes) :
    equal (x :: xs) (lower x :: ys) = equal xs ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [equal,List.map_cons,beq_iff_eq,List.cons.injEq,true_and]

private theorem equalLoop (h : At s 0x226e) (byte : octet s 0 = x.toBitVec)
    (nz : x ≠ 0) (left : CStringAt s (gpr s 7) xs) (right : CStringAt s (gpr s 6) ys) :
    MatchResult s (x::xs) ys := by
  induction xs generalizing x s ys
  all_goals
    obtain ⟨a,pa,ka⟩ := equalCompare h byte right
    have scan := scanStep pa (by
      intro r n m k _ _
      apply ka
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨n,m,k⟩)
    by_cases ok : lower x = ys.headD 0
    case neg =>
      rw [ite_eq_right ok] at scan
      exact scan.next (mismatch scan.toAt ok)
    rw [ite_eq_left ok] at scan
    cases ys with
    | nil => exact (lowerNZ x nz ok).elim
    | cons y ys =>
      rw [List.headD_cons] at ok
      subst y
      have lhs := cMove left scan.mem
      rw [← ka 7 (by decide)] at lhs
      obtain ⟨b,pb,val,rb,lb⟩ := equalNext scan.toAt lhs
      have rhs : CStringAt b (gpr b 6) ys := by
        rw [lb,ka 6 (by decide)]
        exact cNext right (pb.mem.trans scan.mem)
      apply (scan.join pb).next
      unfold MatchResult
      rw [equalCons]
      first
      | exact equalEnd pb.toAt rhs
      | rename_i z tail ih
        have zne : z ≠ 0 := fun e => left.clean (List.mem_cons.mpr (.inl e.symm))
        rw [List.headD_cons,ite_eq_right zne] at pb
        have src : CStringAt b (gpr b 7) tail := by
          rw [rb]; exact cNext lhs pb.mem
        exact ih pb.toAt val zne src rhs

private theorem equalBody (h : At s 0x2265) (left : CStringAt s (gpr s 7) xs)
    (right : CStringAt s (gpr s 6) ys) : MatchResult s xs ys := by
  obtain ⟨a,pa,byte,ra_,la⟩ := equalRead h left
  have rhs : CStringAt a (gpr a 6) ys := by rw [la]; exact cMove right pa.mem
  cases xs with
  | nil => exact pa.next (equalEnd pa.toAt rhs)
  | cons x xs =>
    have nz : x ≠ 0 := fun e => left.clean (List.mem_cons.mpr (.inl e.symm))
    rw [List.headD_cons,ite_eq_right nz] at pa
    obtain ⟨b,pb,gb⟩ := (ProtectedPath.start pa.toAt).edit (op := op226b h.wide) 0x226e 7
      (gpr a 7 + 1) (pinned226b h.wide) pa.ip rfl rfl
    have scan := scanStep pb (by intro r _ _ _ _ k; rw [gb,setReg,ite_eq_right k])
    apply (pa.join scan).next
    apply equalLoop pb.toAt (by rw [octet,gb]; exact byte) nz
    · rw [gb]
      change CStringAt b (gpr a 7 + 1) xs
      rw [ra_]
      exact cNext left (pb.mem.trans pa.mem)
    · rw [gb]; exact cMove rhs pb.mem

theorem equalMachine [Separate σ] (h : Saved s 0x2261 1 [ra]) (target : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (left : CStringAt s (gpr s 7) xs) (right : CStringAt s (gpr s 6) ys)
    (leftBound : (gpr s 7).toNat + xs.length + 9 ≤ (stackPtr s).toNat)
    (rightBound : (gpr s 6).toNat + ys.length + 9 ≤ (stackPtr s).toNat) :
    ∃ u, CheckedPath s u (Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat ∧ SafePC ra) ∧
      ReadyToStep u ∧ u.RIP = ra ∧ stackPtr u = stackPtr s + 8 ∧
      Kept s u ∧ gpr u 0 = boolWord (equal xs ys) ∧
      Binary.Change s u ((stackPtr s).toNat - 8) (stackPtr s).toNat := by
  obtain ⟨a,pa,da,ch⟩ := save h 0x2262 5 1 (pinned2261 h.wide)
    (op2261 h.wide).step (op2261 h.wide).writes rfl
  have edgeda := CertStep.ofStep (savedAt h) (op2261 h.wide)
    ⟨h.rip,h.bank.room⟩ (pinned2261 h.wide) (by decide)
    (by rw [pa.rip]; decide) da.single
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start (savedAt pa)).edit (op := op2262 h.wide) 0x2265 5
    (gpr a 4) (pinned2262 h.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have dist : (stackPtr a).toNat + 8 = (stackPtr s).toNat := da.rsp
  have small := (stackPtr a).isLt
  have lhs : CStringAt b (gpr b 7) xs := by
    have addr : gpr b 7 = gpr s 7 := by rw [gb]; exact da.saved _ (by decide)
    rw [addr]
    exact ⟨left.src.move (ch.then (.still pb.mem)) (by rw [List.length_append,List.length_singleton]; omega) (by omega),left.clean⟩
  have rhs : CStringAt b (gpr b 6) ys := by
    have addr : gpr b 6 = gpr s 6 := by rw [gb]; exact da.saved _ (by decide)
    rw [addr]
    exact ⟨right.src.move (ch.then (.still pb.mem)) (by rw [List.length_append,List.length_singleton]; omega) (by omega),right.clean⟩
  obtain ⟨c,pc,result⟩ := equalBody pb.toAt lhs rhs
  have fc : Saved c 0x229c 0 [gpr s 5,ra] :=
    ⟨pc.mapped,pc.wide,pc.ready,pc.ip,pa.bank.same (pc.rsp.trans sp) (pc.mem.trans pb.mem)⟩
  obtain ⟨d,pd,rd⟩ := restore fc 0x229d 5 1 (pinned229c h.wide)
    (op229c h.wide).step (op229c h.wide).writes rfl
  have edgerd := CertStep.ofStep (savedAt fc) (op229c h.wide)
    ⟨fc.rip,fc.bank.used.1⟩ (pinned229c h.wide) (by decide)
    (by rw [pd.rip]; decide) rd.step
  obtain ⟨u,ret⟩ := done pd target (pinned229d h.wide)
  have backEdge := CertStep.ofStep (savedAt pd) (op229d h.wide)
    ⟨⟨pd.rip,pd.bank.used.1⟩,by rw [pd.bank.top]; exact target⟩
    (pinned229d h.wide) (by decide) (by rw [ret.rip,pd.bank.top]; exact safe.edge _) ret.step
  have pop : stackPtr d = stackPtr c + 8 := rd.rsp
  have tail := (returnStep backEdge ret.mem).before
    ((pb.safe.join pc.safe).join (fixedStep edgerd pd.rip rd.mem))
  have checked : CheckedPath s u (Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat ∧ SafePC ra) := by
    refine ⟨.cons edgeda tail.cert,?_⟩
    rintro ⟨room,away⟩
    exact (stackStep edgeda pa.rip ch (by omega)).join
      (tail.guarded (by rw [ret.rip,pd.bank.top]; exact away))
  refine ⟨u,checked,
    ret.ready,ret.rip.trans pd.bank.top,by rw [ret.rsp,pop,pc.rsp,sp,da.one],?_,
    by rw [ret.keep 0 (by decide),rd.keep 0 (by decide),result],
    (ch.then (.still (ret.mem.trans (rd.mem.trans (pc.mem.trans pb.mem))))).expand
      (by omega) (Nat.le_refl _)⟩
  intro j member
  have ns := untouchedSP member
  rw [ret.keep j (by simpa using ns)]
  by_cases bp : j = 5
  · subst j; exact rd.set
  rw [rd.keep j (by simp; exact ⟨ns,bp⟩),pc.kept _ member,gb,setReg,ite_eq_right bp]
  exact da.saved _ (by simpa using ns)

end

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem equalWalk : EqualWalk := by
  intro s ra xs ys p limit safe left right low high
  obtain ⟨u,path,ret⟩ := Http.Cpu.HighLinesMachine.equalMachine p limit safe left right low high
  exact ⟨u,CleanProtectedWalk.forgetWalk path.cert,ret⟩

theorem protectedEqual : ProtectedEqual := by
  intro s ra xs ys p limit safe left right low high room away
  obtain ⟨u,path,ret⟩ := Http.Cpu.HighLinesMachine.equalMachine p limit safe left right low high
  exact ⟨u,path.guarded ⟨room,away⟩,ret⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
