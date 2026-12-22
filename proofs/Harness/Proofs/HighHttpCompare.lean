import Harness.Proofs.HighAdmitProtectedCompare
import Harness.Proofs.ServiceObservableLibCompare
import Harness.Proofs.ServiceElfOpsUlib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open ToolsArgs (Returned LibLayout libSpill CStringAt octetEq)
open JobChannel.Controller.UTF8
open JobChannel.Controller (word32 natWord32 octet_wide)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open ServiceElf.Ops ServiceElf.Ulib
open History.Machine (PrivateCursor PrivatePC privateExec privateStill)

private theorem x10e (h : PrivateCursor strncmpCode origin s 0x10e) :
    ∃ t, PrivateCursor strncmpCode origin t 0x111 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned10e h.wide) h 0x111
    (op10e h.wide).step (op10e h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,Component.rip]; simp; exact ne) rfl

private theorem x111 (h : PrivateCursor strncmpCode origin s 0x111) :
    ∃ t, PrivateCursor strncmpCode origin t 0x114 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned111 h.wide) h 0x114
    (op111 h.wide).step (op111 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x114 [DataModel σ] (h : PrivateCursor strncmpCode origin s 0x114) :
    ∃ t, PrivateCursor strncmpCode origin t (if cond s 4 then 0x131 else 0x116) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned114 h.wide) h (if cond s 4 then 0x131 else 0x116)
    (op114 h.wide).step (op114 h.wide).writes h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x131 else pcAt 0x116) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x116 (h : PrivateCursor strncmpCode origin s 0x116) :
    ∃ t, PrivateCursor strncmpCode origin t 0x118 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned116 h.wide) h 0x118
    (op116 h.wide).step (op116 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,Component.flags,Component.rip]; simp; exact ne) rfl

private theorem x118 [DataModel σ] (h : PrivateCursor strncmpCode origin s 0x118) (rd : DataReadable s (gpr s 7 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PrivateCursor strncmpCode origin t 0x11c ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 7 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned118 h.wide) h 0x11c
    (op118 h.wide).step (op118 h.wide).writes ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,Component.rip]; simp; exact ne) rfl

private theorem x11c [DataModel σ] (h : PrivateCursor strncmpCode origin s 0x11c) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PrivateCursor strncmpCode origin t 0x120 ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned11c h.wide) h 0x120
    (op11c h.wide).step (op11c h.wide).writes ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,Component.rip]; simp; exact ne) rfl

private theorem x120 (h : PrivateCursor strncmpCode origin s 0x120) :
    ∃ t, PrivateCursor strncmpCode origin t 0x122 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned120 h.wide) h 0x122
    (op120 h.wide).step (op120 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x122 [DataModel σ] (h : PrivateCursor strncmpCode origin s 0x122) :
    ∃ t, PrivateCursor strncmpCode origin t (if cond s 4 then 0x135 else 0x124) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned122 h.wide) h (if cond s 4 then 0x135 else 0x124)
    (op122 h.wide).step (op122 h.wide).writes h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x135 else pcAt 0x124) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x124 (h : PrivateCursor strncmpCode origin s 0x124) :
    ∃ t, PrivateCursor strncmpCode origin t 0x127 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == octet s 8) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned124 h.wide) h 0x127
    (op124 h.wide).step (op124 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) (octet s 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x127 [DataModel σ] (h : PrivateCursor strncmpCode origin s 0x127) :
    ∃ t, PrivateCursor strncmpCode origin t (if cond s 5 then 0x135 else 0x129) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned127 h.wide) h (if cond s 5 then 0x135 else 0x129)
    (op127 h.wide).step (op127 h.wide).writes h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x135 else pcAt 0x129) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x129 (h : PrivateCursor strncmpCode origin s 0x129) :
    ∃ t, PrivateCursor strncmpCode origin t 0x12c ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned129 h.wide) h 0x12c
    (op129 h.wide).step (op129 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,Component.flags,Component.rip]; simp; exact ne) rfl

private theorem x12c (h : PrivateCursor strncmpCode origin s 0x12c) :
    ∃ t, PrivateCursor strncmpCode origin t 0x12f ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned12c h.wide) h 0x12f
    (op12c h.wide).step (op12c h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,Component.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x12f [DataModel σ] (h : PrivateCursor strncmpCode origin s 0x12f) :
    ∃ t, PrivateCursor strncmpCode origin t (if cond s 5 then 0x118 else 0x131) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned12f h.wide) h (if cond s 5 then 0x118 else 0x131)
    (op12f h.wide).step (op12f h.wide).writes h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x118 else pcAt 0x131) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x131 (h : PrivateCursor strncmpCode origin s 0x131) :
    ∃ t, PrivateCursor strncmpCode origin t 0x133 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned131 h.wide) h 0x133
    (op131 h.wide).step (op131 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,Component.flags,Component.rip]; simp; exact ne) rfl

private theorem x133 [DataModel σ] [StackModel σ] (h : PrivateCursor strncmpCode origin s 0x133) :
    ∃ t, PrivateCursor strncmpCode origin t 0x13b ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned133 h.wide) h 0x13b
    (op133 h.wide).step (op133 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x135 (h : PrivateCursor strncmpCode origin s 0x135) :
    ∃ t, PrivateCursor strncmpCode origin t 0x139 ∧
      gpr t = setReg (gpr s) 1 ((octet s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned135 h.wide) h 0x139
    (op135 h.wide).step (op135 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,Component.rip]; simp; exact ne) rfl

private theorem x139 (h : PrivateCursor strncmpCode origin s 0x139) :
    ∃ t, PrivateCursor strncmpCode origin t 0x13b ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 - dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec (pin := pinned139 h.wide) h 0x13b
    (op139 h.wide).step (op139 h.wide).writes h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,Component.flags,Component.rip]; simp; exact ne) rfl

variable [DataModel σ] [StackModel σ] {xs ys : Bytes} {x y : UInt8} {k : Nat}

private theorem endN (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s)) (l : LibLayout strncmpCode s) (h : ProtectedLibAt strncmpCode s t 0x131 (libSpill s)) :
    ProtectedCompareResult strncmpCode s [] [] := by
  obtain ⟨a,pa,ga⟩ := x131 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := x133 pa
  have ha := h.scratch pb (by intro r n _ _ _ _; rw [gb,ga,setReg,ite_eq_right n])
  obtain ⟨u,hu,cert⟩ := protectedLibLeave away safe ha l.toLibMemory 0x13c rfl rfl rfl rfl rfl
  rw [gb,ga,BitVec.xor_self] at hu
  exact ⟨u,0,hu,cert,by simp⟩

private theorem differentN (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s)) (l : LibLayout strncmpCode s)
    (h : ProtectedLibAt strncmpCode s t 0x135 (libSpill s))
    (vx : gpr t 0 = x.toBitVec.setWidth 64) (vy : octet t 8 = y.toBitVec)
    (diff : x ≠ y) (fail : xs ≠ ys) : ProtectedCompareResult strncmpCode s xs ys := by
  obtain ⟨a,pa,ga⟩ := x135 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := x139 pa
  have hb := h.scratch pb (by
    intro r n m _ _ _; rw [gb,ga]; simp only [setReg,ite_eq_right n,ite_eq_right m])
  have v : dword a 0 = word32 x.toNat := by rw [dword,ga,vy]; exact (congrArg (BitVec.setWidth 32) vx).trans (byte32 x)
  have w : dword a 1 = word32 y.toNat := by rw [dword,ga,vy]; exact byte32 _
  obtain ⟨u,hu,cert⟩ := protectedLibLeave away safe hb l.toLibMemory 0x13c rfl rfl rfl rfl rfl
  rw [gb,v,w] at hu
  exact ⟨u,word32 x.toNat - word32 y.toNat,hu,cert,by rw [subByte]; simp [diff,fail]⟩

omit [Bindings] [DataModel σ] [StackModel σ] in
private theorem zeroN : ∀ x : UInt8, (word32 x.toNat == 0) = decide (x = 0) := by decide

private theorem loopN (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s)) (l : LibLayout strncmpCode s)
    (h : ProtectedLibAt strncmpCode s t (if ys = [] then 0x131 else 0x118) (libSpill s))
    (left : CStringAt t (bump (gpr t 7) k) xs) (right : CStringAt t (bump (gpr t 6) k) ys)
    (idx : ys ≠ [] → gpr t 1 = BitVec.ofNat 64 k)
    (len : gpr t 2 = BitVec.ofNat 64 (k+ys.length))
    (small : k + ys.length < 2^64) :
    ProtectedCompareResult strncmpCode s (xs.take ys.length) ys := by
  induction ys generalizing k t xs with
  | nil => simpa only [List.length_nil,List.take_zero] using endN away safe l h
  | cons y ys ih =>
    rw [List.length_cons] at small len
    rw [ite_eq_right (by simp)] at h
    specialize idx (by simp)
    have ptr : gpr t 7 + (gpr t 1 <<< 0) + 0 = bump (gpr t 7) k + 0 := by
      rw [BitVec.shiftLeft_zero,idx]; rfl
    obtain ⟨a,pa,ga⟩ := x118 (PrivateCursor.start h.toSite) (by rw [ptr]; exact (cByte left).1)
    have ptr' : gpr a 6 + (gpr a 1 <<< 0) + 0 = bump (gpr t 6) k + 0 := by
      rw [BitVec.shiftLeft_zero,ga]
      change gpr t 6 + gpr t 1 + 0 = _
      rw [idx]; rfl
    have src := cByte (cMove right pa.mem)
    obtain ⟨b,pb,gb⟩ := x11c pa (by rw [ptr']; exact src.1)
    obtain ⟨c,pc,gc,fc⟩ := x120 pb
    obtain ⟨d,pd,gd⟩ := x122 pc
    have vx : gpr b 0 = (xs.headD 0).toBitVec.setWidth 64 := by rw [gb,ga,ptr,(cByte left).2]; rfl
    have vy : octet b 8 = y.toBitVec := by rw [octet,gb,ptr',src.2]; exact narrow _ _
    rw [fc,dword,vx,byte32,zeroN] at pd
    have ny : y ≠ 0 := fun eq => right.clean (List.mem_cons.mpr (.inl eq.symm))
    cases xs with
    | nil =>
      have hd := h.scratch pd (by
        intro r n _ _ _ m
        rw [gd,gc,gb,ga]; simp only [setReg,ite_eq_right n,ite_eq_right m])
      exact differentN (x := 0) (y := y) away safe l hd (by rw [gd,gc]; exact vx)
        (by rw [octet,gd,gc]; exact vy) (Ne.symm ny) (by simp)
    | cons x xs =>
      have nx : x ≠ 0 := fun eq => left.clean (List.mem_cons.mpr (.inl eq.symm))
      rw [List.headD_cons,decide_eq_false nx] at pd
      rw [List.headD_cons] at vx
      obtain ⟨e,pe,ge,fe⟩ := x124 pd
      obtain ⟨f,pf,gf⟩ := x127 pe
      have ax : octet d 0 = x.toBitVec := by rw [octet,gd,gc,vx,octet_wide]
      have ay : octet d 8 = y.toBitVec := by rw [octet,gd,gc]; exact vy
      rw [fe,ax,ay,octetEq] at pf
      by_cases same : x = y
      case neg =>
        rw [decide_eq_false same] at pf
        have hf := h.scratch pf (by
          intro r n _ _ _ m
          rw [gf,ge,gd,gc,gb,ga]; simp only [setReg,ite_eq_right n,ite_eq_right m])
        exact differentN (x := x) (y := y) away safe l hf (by rw [gf,ge,gd,gc,vx])
          (by rw [octet,gf,ge]; exact ay) same (by simp [same])
      subst y
      rw [decide_eq_true rfl] at pf
      obtain ⟨g,pg,gg⟩ := x129 pf
      obtain ⟨v,pv,gv,fv⟩ := x12c pg
      obtain ⟨u,pu,gu⟩ := x12f pv
      have count : gpr g 2 = BitVec.ofNat 64 (k+1+ys.length) := by
        rw [gg,gf,ge,gd,gc,gb,ga,show k+1+ys.length = k+(ys.length+1) by omega]; exact len
      have next : gpr g 1 = BitVec.ofNat 64 (k+1) := by
        rw [gg,gf,ge,gd,gc,gb,ga,BitVec.ofNat_add]; exact congrArg (· + (1 : Word)) idx
      have step : (if cond v 5 then 0x118 else 0x131 : Nat) =
          if ys = [] then 0x131 else 0x118 := by
        rw [fv,count,next,countCompare (by omega) (by omega)]
        cases ys <;> simp
      rw [step] at pu
      have hu := h.scratch pu (by
        intro r n0 n1 _ _ n8
        rw [gu,gv,gg,gf,ge,gd,gc,gb,ga]; simp only [setReg,ite_eq_right n0,ite_eq_right n1,ite_eq_right n8])
      have lhs : CStringAt u (bump (gpr u 7) (k+1)) xs := by
        rw [gu,gv,gg,gf,ge,gd,gc,gb,ga,bump_add]; exact cNext left pu.mem
      have rhs : CStringAt u (bump (gpr u 6) (k+1)) ys := by
        rw [gu,gv,gg,gf,ge,gd,gc,gb,ga,bump_add]; exact cNext right pu.mem
      have go := ih hu lhs rhs (by intro _; rw [gu,gv,next]) (by rw [gu,gv,count]) (by omega)
      simpa only [ProtectedCompareResult,List.length_cons,List.take_succ_cons,List.cons.injEq,true_and] using go

theorem protectedStrncmpRet [Separate σ] (above : Launch.Machine.srcEnd ≤ (pushAddr s).toNat)
    (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s)) (h : Binary.Site strncmpCode s 0x10d) (l : LibLayout strncmpCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s →
      CStringAt t (gpr s 7) xs ∧ CStringAt t (gpr s 6) ys)
    (len : gpr s 2 = BitVec.ofNat 64 ys.length) (small : ys.length < 2^64) :
    ProtectedCompareResult strncmpCode s (xs.take ys.length) ys := by
  obtain ⟨a,ha,keep⟩ := protectedLibEnterAbove above h l 0x10e 0x111 (fun p => x10e p) rfl rfl rfl
  obtain ⟨b,pb,gb,fb⟩ := x111 (PrivateCursor.start ha.toSite)
  obtain ⟨d,pd,gd⟩ := x114 pb
  rw [fb,keep 2 (by decide) (by decide),len] at pd
  by_cases empty : ys = []
  · subst ys
    simpa only [List.length_nil,List.take_zero] using
      endN away safe l (ha.scratch pd (by intro r _ _ _ _ _; rw [gd,gb]))
  rw [ToolsArgs.countNonzero (List.length_pos_iff.mpr empty) small] at pd
  obtain ⟨e,pe,ge⟩ := x116 pd
  have he := ha.scratch pe (by intro r _ n _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n])
  obtain ⟨left,right⟩ := src e he.mem
  refine loopN (k := 0) (t := e) away safe l ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ite_eq_right empty]; exact he
  · rw [bump_zero,ge,gd,gb]; rw [← keep 7 (by decide) (by decide)] at left; exact left
  · rw [bump_zero,ge,gd,gb]; rw [← keep 6 (by decide) (by decide)] at right; exact right
  · intro _; rw [ge,BitVec.xor_self]; rfl
  · rw [ge,gd,gb,Nat.zero_add]; exact (keep 2 (by decide) (by decide)).trans len
  · omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
