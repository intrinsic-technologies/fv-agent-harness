import Harness.Proofs.HighAdmitCleanLib
import Harness.Proofs.HighAdmitProtectedLib
import Harness.Proofs.HighHttpParts
import Harness.Proofs.ProcessTransportCursorLib
import Harness.Proofs.ServiceElfOpsUlib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open ToolsArgs (Returned LibLayout libSpill CStringAt)
open JobChannel.Controller.UTF8
open JobChannel.Controller (word32 natWord32 octet_wide)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open ServiceElf.Ops ServiceElf.Ulib
open History.Machine (PrivateCursor PrivatePC privateExec privateStill)

private theorem x13d (h : PrivateCursor strchrCode origin s 0x13d) :
    ∃ t, PrivateCursor strchrCode origin t 0x140 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned13d h.wide) h 0x140
    (op13d h.wide).step (op13d h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,Component.rip]; simp; exact ne) rfl

private theorem x140 (h : PrivateCursor strchrCode origin s 0x140) :
    ∃ t, PrivateCursor strchrCode origin t 0x144 ∧
      gpr t = setReg (gpr s) 1 (((octet s 6).signExtend 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned140 h.wide) h 0x144
    (op140 h.wide).step (op140 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,Component.rip]; simp; exact ne) rfl

private theorem x144 [DataModel σ] (h : PrivateCursor strchrCode origin s 0x144) (rd : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, PrivateCursor strchrCode origin t 0x147 ∧
      gpr t = setReg (gpr s) 2 (((memLoad s.external (gpr s 7 + 0) 8).signExtend 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned144 h.wide) h 0x147
    (op144 h.wide).step (op144 h.wide).writes ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,Component.rip]; simp; exact ne) rfl

private theorem x147 (h : PrivateCursor strchrCode origin s 0x147) :
    ∃ t, PrivateCursor strchrCode origin t 0x149 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 1 == dword s 2) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned147 h.wide) h 0x149
    (op147 h.wide).step (op147 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (dword s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem x149 [DataModel σ] (h : PrivateCursor strchrCode origin s 0x149) :
    ∃ t, PrivateCursor strchrCode origin t (if cond s 4 then 0x163 else 0x14b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned149 h.wide) h (if cond s 4 then 0x163 else 0x14b)
    (op149 h.wide).step (op149 h.wide).writes h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x163 else pcAt 0x14b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x14c (h : PrivateCursor strchrCode origin s 0x14c) :
    ∃ t, PrivateCursor strchrCode origin t 0x14f ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned14c h.wide) h 0x14f
    (op14c h.wide).step (op14c h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,Component.rip]; simp; exact ne) rfl

private theorem x14f (h : PrivateCursor strchrCode origin s 0x14f) :
    ∃ t, PrivateCursor strchrCode origin t 0x151 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 2 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned14f h.wide) h 0x151
    (op14f h.wide).step (op14f h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 2 &&& octet s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x151 [DataModel σ] (h : PrivateCursor strchrCode origin s 0x151) :
    ∃ t, PrivateCursor strchrCode origin t (if cond s 4 then 0x160 else 0x153) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned151 h.wide) h (if cond s 4 then 0x160 else 0x153)
    (op151 h.wide).step (op151 h.wide).writes h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x160 else pcAt 0x153) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x153 [DataModel σ] (h : PrivateCursor strchrCode origin s 0x153) (rd : DataReadable s (gpr s 0 + 1) 1) :
    ∃ t, PrivateCursor strchrCode origin t 0x157 ∧
      gpr t = setReg (gpr s) 2 (((memLoad s.external (gpr s 0 + 1) 8).signExtend 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned153 h.wide) h 0x157
    (op153 h.wide).step (op153 h.wide).writes ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,Component.rip]; simp; exact ne) rfl

private theorem x157 (h : PrivateCursor strchrCode origin s 0x157) :
    ∃ t, PrivateCursor strchrCode origin t 0x15a ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned157 h.wide) h 0x15a
    (op157 h.wide).step (op157 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,Component.flags,Component.rip]; simp; exact ne) rfl

private theorem x15a (h : PrivateCursor strchrCode origin s 0x15a) :
    ∃ t, PrivateCursor strchrCode origin t 0x15c ∧
      gpr t = gpr s ∧
      cond t 5 = !(dword s 1 == dword s 2) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned15a h.wide) h 0x15c
    (op15a h.wide).step (op15a h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (dword s 1) (dword s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x15c [DataModel σ] (h : PrivateCursor strchrCode origin s 0x15c) :
    ∃ t, PrivateCursor strchrCode origin t (if cond s 5 then 0x14f else 0x15e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned15c h.wide) h (if cond s 5 then 0x14f else 0x15e)
    (op15c h.wide).step (op15c h.wide).writes h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x14f else pcAt 0x15e) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x15e [DataModel σ] [StackModel σ] (h : PrivateCursor strchrCode origin s 0x15e) :
    ∃ t, PrivateCursor strchrCode origin t 0x162 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned15e h.wide) h 0x162
    (op15e h.wide).step (op15e h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x160 (h : PrivateCursor strchrCode origin s 0x160) :
    ∃ t, PrivateCursor strchrCode origin t 0x162 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned160 h.wide) h 0x162
    (op160 h.wide).step (op160 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,Component.flags,Component.rip]; simp; exact ne) rfl

section
omit [Bindings]
private def searchLocation (p : Word) (xs : Bytes) (x : UInt8) :=
  if x ∈ xs then bump p (xs.idxOf x) else 0

private theorem location_eq (p : Word) (xs : Bytes) (x : UInt8) (nz : x ≠ 0)
    (eq : x = xs.headD 0) : searchLocation p xs x = p := by
  cases xs with
  | nil => exact False.elim (nz eq)
  | cons y ys =>
    change x = y at eq
    subst y
    simp [searchLocation,bump_zero]

private theorem location_ne (p : Word) (xs : Bytes) (x y : UInt8) (ne : x ≠ y) :
    searchLocation p (y::xs) x = searchLocation (p+1) xs x := by
  simp only [searchLocation,List.mem_cons,ne,false_or,List.idxOf_cons,beq_iff_eq,
    Ne.symm ne,ite_false]
  split
  · rw [show xs.idxOf x + 1 = 1 + xs.idxOf x by omega,bump_add]; rfl
  · rfl

private def extend8 (b : UInt8) : Word := (b.toBitVec.signExtend 32).setWidth 64
private theorem low8 : ∀ x : UInt8, (extend8 x).setWidth 8 = x.toBitVec := by decide

private theorem extend_eq (x y : UInt8) :
    ((extend8 x).setWidth 32 == (extend8 y).setWidth 32) = decide (x=y) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro eq
    have h := congrArg (BitVec.setWidth 8) eq
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide),
      low8,low8] at h
    exact UInt8.toBitVec_inj.mp h
  · intro eq; rw [eq]
end

variable [DataModel σ] [StackModel σ] {xs : Bytes} {x : UInt8}

private theorem findLoop (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s)) (l : LibLayout strchrCode s)
    (h : ProtectedLibAt strchrCode s t 0x14f (libSpill s)) (str : CStringAt t (gpr t 0) xs)
    (needle : gpr t 1 = extend8 x) (ch : gpr t 2 = extend8 (xs.headD 0))
    (ne : x ≠ xs.headD 0) (nz : x ≠ 0) :
    ∃ u, Returned strchrCode s u (libSpill s) (searchLocation (gpr t 0) xs x) ∧ ProtectedWalk s u := by
  induction xs generalizing t with
  | nil =>
    obtain ⟨a,pa,ga,fa⟩ := x14f (PrivateCursor.start h.toSite)
    obtain ⟨b,pb,gb⟩ := x151 pa
    rw [fa,octet,ch,low8,byteEq] at pb
    obtain ⟨c,pc,gc⟩ := x160 pb
    have hc := h.scratch pc (by intro j n _ _ _ _; rw [gc,gb,ga,setReg,ite_eq_right n])
    obtain ⟨u,hu,cert⟩ := protectedLibLeave away safe hc l.toLibMemory 0x163 rfl rfl rfl rfl rfl
    rw [gc,BitVec.xor_self] at hu
    rw [searchLocation,ite_eq_right (by simp)]
    exact ⟨u,hu,cert⟩
  | cons y ys ih =>
    have yn : y ≠ 0 := fun e => str.clean (List.mem_cons.mpr (.inl e.symm))
    obtain ⟨a,pa,ga,fa⟩ := x14f (PrivateCursor.start h.toSite)
    obtain ⟨b,pb,gb⟩ := x151 pa
    rw [fa,octet,ch,low8,byteEq,List.headD_cons,decide_eq_false yn] at pb
    have right := cNext str pb.mem
    have same : gpr b 0 + 1 = gpr t 0 + 1 + 0 := by rw [gb,ga]; exact (BitVec.add_zero _).symm
    obtain ⟨c,pc,gc⟩ := x153 pb (by rw [same]; exact (cByte right).1)
    obtain ⟨d,pd,gd⟩ := x157 pc
    obtain ⟨e,pe,ge,fe⟩ := x15a pd
    obtain ⟨f,pf,gf⟩ := x15c pe
    have val : gpr d 2 = extend8 (ys.headD 0) := by rw [gd,gc,same,(cByte right).2]; rfl
    have key : gpr d 1 = extend8 x := by rw [gd,gc,gb,ga]; exact needle
    have next : gpr f 0 = gpr t 0 + 1 := by rw [gf,ge,gd,gc,gb,ga]; rfl
    rw [fe,dword,dword,val,key,extend_eq] at pf
    have hf := h.move pf (by
      intro j hj
      have free : ∀ r ∈ libFixed, r ≠ 0 ∧ r ≠ 2 := by decide
      obtain ⟨n0,n2⟩ := free j hj
      rw [gf,ge,gd,gc,gb,ga]; simp only [setReg,ite_eq_right n0,ite_eq_right n2])
    rw [location_ne _ _ _ y ne,← next]
    by_cases yes : x = ys.headD 0
    · rw [decide_eq_true yes] at hf
      obtain ⟨g,pg,gg⟩ := x15e (PrivateCursor.start hf.toSite)
      have hg := hf.move pg (by intro j _; rw [gg])
      obtain ⟨u,hu,cert⟩ := protectedLibLeave away safe hg l.toLibMemory 0x163 rfl rfl rfl rfl rfl
      rw [gg] at hu
      rw [location_eq _ _ _ nz yes]
      exact ⟨u,hu,cert⟩
    · rw [decide_eq_false yes] at hf
      exact ih hf (by rw [next]; exact cNext str pf.mem) (by rw [gf,ge,key])
        (by rw [gf,ge,val]) yes

theorem protectedStrchrRet [Separate σ] (above : Launch.Machine.srcEnd ≤ (pushAddr s).toNat)
    (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s)) (h : Binary.Site strchrCode s 0x13d) (l : LibLayout strchrCode s)
    (read : DataReadable s (stackPtr s) 8) (start : CStringAt s (gpr s 7) xs)
    (src : ∀ t : X86.State σ, t.external = libSpill s → CStringAt t (gpr s 7) xs)
    (key : octet s 6 = x.toBitVec) (nz : x ≠ 0) :
    ∃ t m, (m = s.external ∨ m = libSpill s) ∧ Returned strchrCode s t m
      (if x ∈ xs then bump (gpr s 7) (xs.idxOf x) else 0) ∧ ProtectedWalk s t := by
  obtain ⟨a,pa,ga⟩ := x13d (PrivateCursor.start h)
  obtain ⟨b,pb,gb⟩ := x140 pa
  have addr : gpr b 7 = gpr s 7 := by rw [gb,ga]; rfl
  have str := cMove start pb.mem
  obtain ⟨c,pc,gc⟩ := x144 pb (by rw [addr]; exact (cByte str).1)
  obtain ⟨d,pd,gd,fd⟩ := x147 pc
  obtain ⟨e,pe,ge⟩ := x149 pd
  have needle : gpr c 1 = extend8 x := by
    have arg : octet a 6 = x.toBitVec := by rw [octet,ga]; exact key
    rw [gc,gb,arg]; rfl
  have ch : gpr c 2 = extend8 (xs.headD 0) := by rw [gc,addr,(cByte str).2]; rfl
  have save : Keep s e [0,1,2] := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [ge,gd,gc,gb,ga]; simp only [setReg,hj.1,hj.2.1,hj.2.2,ite_false]
  have sp : stackPtr e = stackPtr s := save 4 (by decide)
  have dest : stackTop e = stackTop s := by
    change memLoad e.external (stackPtr e) 64 = _
    rw [sp,pe.mem]; rfl
  have val : gpr e 0 = gpr s 7 := by rw [ge,gd,gc,gb,ga]; rfl
  rw [fd,dword,dword,needle,ch,extend_eq] at pe
  change ∃ t m, _ ∧ Returned strchrCode s t m (searchLocation (gpr s 7) xs x) ∧ ProtectedWalk s t
  by_cases same : x = xs.headD 0
  · rw [decide_eq_true same] at pe
    obtain ⟨t,last⟩ := ret pe.toSite (by rw [sp]; exact read.of_external_eq pe.mem)
      (by rw [dest]; exact l.target) rfl rfl
    have edge := certRecord (pin := pinned163 h.wide) pe.toSite (op163 h.wide).step (op163 h.wide).writes
      ⟨⟨pe.rip,by rw [sp]; exact read.of_external_eq pe.mem⟩,by rw [dest]; exact l.target⟩
      rfl rfl last.step (by rw [last.rip,dest]; exact safe.edge _)
    have path := pe.route.join (u := t)
      (.cons (by rw [Member,pe.rip]; decide) last.step (.nil _))
    rw [location_eq _ _ _ nz same]
    refine ⟨t,s.external,Or.inl rfl,⟨.start path,last.rip.trans dest,last.ready,
      by rw [last.rsp,sp],last.mem.trans pe.mem,?_,(last.keep 0 (by decide)).trans val⟩,pe.secure.join
        (.one edge (privateStill last.mem) (away.target (last.rip.trans dest)))⟩
    intro j hj
    have free : ∀ j ∈ preserved, j ∉ ([4] : List Reg) ∧ j ∉ ([0,1,2] : List Reg) := by decide
    exact (last.keep j (free j hj).1).trans (save j (free j hj).2)
  rw [decide_eq_false same] at pe
  have push : pushAddr e = pushAddr s := by rw [pushAddr,sp]; rfl
  have spill : libSpill e = libSpill s := by rw [libSpill,push,pe.mem,save 5 (by decide)]; rfl
  have le : LibLayout strchrCode e := by
    refine ⟨⟨?_,?_,by rw [dest]; exact l.target⟩,by rw [push]; exact l.room.of_external_eq pe.mem⟩
    · intro t mem; exact l.code t (mem.trans spill)
    · intro t mem
      rw [push,sp,dest,save 5 (by decide)]
      exact l.slot t (mem.trans spill)
  obtain ⟨f,hf,keep⟩ := protectedLibEnterAbove (by rw [push]; exact above) pe.toSite le 0x14c 0x14f (fun p => x14c p) rfl rfl rfl
  have body : ProtectedLibAt strchrCode s f 0x14f (libSpill s) := by
    refine ⟨hf.toSite,pe.route.join hf.path,pe.secure.join hf.guard,hf.mem.trans spill,hf.sp.trans push,?_⟩
    intro j hj
    exact (hf.saved j hj).trans (save j
      ((show ∀ j ∈ ([3,12,13,14,15] : List Reg), j ∉ ([0,1,2] : List Reg) by decide) j hj))
  have cur := (keep 0 (by decide) (by decide)).trans val
  obtain ⟨t,r,cert⟩ := findLoop away safe l body (xs := xs) (x := x) (by rw [cur]; exact src f body.mem)
    (by rw [keep 1 (by decide) (by decide),ge,gd,needle])
    (by rw [keep 2 (by decide) (by decide),ge,gd,ch]) same nz
  rw [cur] at r
  exact ⟨t,libSpill s,Or.inr rfl,r,cert⟩

end

open Http Http.Cpu
open Secure (globalEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {i j : Nat} {x : UInt8} {xs : Bytes}

attribute [local instance] SiteScope.noFill

theorem strchrFromCert (q : FrameAt s i) (call : Pushed s u 0x13d (pcAt j))
    (cert : CertStep s u) (safe : SafeReturn (pcAt j)) (limit : (pcAt j).toNat < 0x100100000)
    (src : CStringAt s (gpr s 7) xs) (fit : (gpr s 7).toNat + xs.length + 1 ≤ globalEnd)
    (byte : octet s 6 = x.toBitVec) (nz : x ≠ 0) (away : ProtectedOffset j := by decide) :
    ∃ t, LocalPath s t j 0 ∧ Kept s t ∧
      gpr t 0 = if x ∈ xs then bump (gpr s 7) (xs.idxOf x) else 0 := by
  obtain ⟨f,_,_,dist⟩ := q.point.push call
  have high := q.point.high
  have delta := Binary.store call.mem (Nat.le_trans q.point.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at delta
  have push : Binary.Change s u globalEnd (stackPtr s).toNat :=
    delta.expand (by omega) (Nat.le_of_eq dist)
  have ptr := call.keep 7 (by decide)
  have key : octet u 6 = x.toBitVec := by rw [octet,call.keep 6 (by decide)]; exact byte
  have start : CStringAt u (gpr u 7) xs := by
    rw [ptr]
    exact ⟨src.src.move push (by rw [List.length_append,List.length_singleton]; exact fit)
      (by decide),src.clean⟩
  have inputs : ∀ v : Slot.CPU, v.external = libSpill u → CStringAt v (gpr u 7) xs := by
    intro v e
    have ch := push.then ((librarySpill f.bank e).expand (by omega) (by omega))
    rw [ptr]
    exact ⟨src.src.move ch (by rw [List.length_append,List.length_singleton]; exact fit)
      (by decide),src.clean⟩
  have layout := libraryLayout f.toFrame (Nat.lt_of_lt_of_le limit f.wide) Ulib.strchrFound
  have ok : SafeReturn (stackTop u) := by rw [f.bank.top]; exact safe
  obtain ⟨t,m,alt,ret,walk⟩ :=
    protectedStrchrRet (by
      have below := pushNat f.bank
      change globalEnd ≤ _
      omega) (by rw [f.bank.top]; exact away) ok (f.toFrame.site Ulib.strchrFound)
      layout f.bank.used.1 start inputs key nz
  have ch : Binary.Change s t globalEnd (stackPtr s).toNat := by
    rcases alt with e|e
    · exact push.then (.still (ret.mem.trans e))
    · exact push.then ((librarySpill f.bank (ret.mem.trans e)).expand (by omega) (by omega))
  have here : At t j :=
    ⟨q.point.toFrame.next ch (by decide),ret.ready,q.point.wide,ret.rip.trans f.bank.top⟩
  have kept := thenKept (singleKept call.keep) ret.saved
  have sp : stackPtr t = stackPtr s := by rw [ret.sp,call.sp,pushAddr,BitVec.sub_add_cancel]
  exact ⟨t,⟨⟨(walk_one call.step).join ret.path.path,
    q.next here ch (by decide) sp (kept 5 (by decide)),sp,kept 5 (by decide),ch⟩,
    .fixed ((HighLines.stackStep cert call.rip delta f.top).join (CleanProtectedWalk.ofReturn walk ret))⟩,kept,
    by rw [ret.value,ptr]⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
