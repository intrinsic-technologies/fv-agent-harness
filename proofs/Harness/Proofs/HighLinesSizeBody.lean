import Harness.Proofs.ServiceHttpSizeBody
import Harness.Proofs.HighLinesNumber
import Harness.Proofs.HighLinesLength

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
open ToolsArgs (CStringAt)
open Ulib (cMove cNext cByte byteEq)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : UInt8} {xs : Bytes}
    {n r i j : Nat} {ans : Option Nat} {p : Word} {vs : List Word}

theorem nonemptySize (h : At s 0x22a9) (src : CStringAt s (gpr s 7) xs) :
    ∃ t, ProtectedPath s t (if xs = [] then 0x2339 else 0x22b5) ∧
      Keep s t [12] ∧ dword t 12 = 0 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op22a9 h.wide) 0x22ac 12
    ((dword s 12 ^^^ dword s 12).setWidth 64) (pinned22a9 h.wide) h.ip rfl rfl
  have read : CStringAt a (gpr a 7) xs := by rw [ga]; exact cMove src pa.mem
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op22ac h.wide) 0x22af
    (pinned22ac h.wide) ⟨pa.ip,(cByte read).1⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op22af h.wide) 0x2339 0x22b5 4
    (pinned22af h.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (memLoad a.external (gpr a 7+0) 8) 0 :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,(cByte read).2,byteEq] at pt
  refine ⟨t,?_,?_,by rw [dword,gt,gb,ga,BitVec.xor_self]; rfl⟩
  · cases xs with
    | nil => exact pt
    | cons x xs =>
      have nz : x ≠ 0 := fun e => src.clean (List.mem_cons.mpr (.inl e.symm))
      rw [List.headD_cons,decide_eq_false nz] at pt
      exact pt
  · intro k off
    have ne : k ≠ 12 := fun eq => off (List.mem_cons.mpr (.inl eq))
    rw [gt,gb,ga,setReg,ite_eq_right ne]

variable [StackModel σ]

theorem sizeStart (h : At s 0x22c9) (radix : (dword s 14).toNat = r) (pos : 0 < r)
    (src : CStringAt s (gpr s 15) (x::xs)) : NumberResult s (sizeLoop r 0 (x::xs)) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op22c9 h.wide) 0x22cc 0
    (mergeGPR 8 (memLoad s.external (gpr s 15 + 0) 8) (gpr s 0))
    (pinned22c9 h.wide) ⟨h.ip,(cByte src).1⟩ rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op22cc h.wide) 0x22ce
    (pinned22cc h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op22ce h.wide) 0x232a 0x22d0 4
    (pinned22ce h.wide) pb.ip rfl rfl
  have byte : octet a 0 = x.toBitVec := by
    rw [octet,ga,(cByte src).2]; exact narrow _ _
  have zf : (CoreTransfer.status b).ZF = ((octet a 0 &&& octet a 0) == 0) := e.flags.2.2.2.1
  have nz : x ≠ 0 := fun e => src.clean (List.mem_cons.mpr (.inl e.symm))
  rw [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,byte,byteEq,decide_eq_false nz] at pc
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op22d0 h.wide) 0x22d3 15
    (gpr c 15 + 1) (pinned22d0 h.wide) pc.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pd.edit (op := op22d3 h.wide) 0x22d8 1
    16 (pinned22d3 h.wide) pd.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op22d8 h.wide) 0x22da 7
    ((dword f 7 ^^^ dword f 7).setWidth 64) (pinned22d8 h.wide) pf.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pg.edit (op := op22da h.wide) 0x22dd 12
    ((dword g 12 ^^^ dword g 12).setWidth 64) (pinned22da h.wide) pg.ip rfl rfl
  have path : NumberPath s t 0x22dd := by
    refine ⟨pt,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with e|e|e|e <;> subst j <;> rw [gt,gg,gf,gd,gc,gb,ga] <;> rfl
  apply path.result
  apply sizeDigits
  refine ⟨pt.toAt,pos,by rw [dword,gt,gg,gf]; rfl,?_,by rw [dword,gt,gg,BitVec.xor_self]; rfl,
    by rw [dword,gt,BitVec.xor_self]; rfl,by rw [octet,gt,gg,gf,gd,gc,gb]; exact byte,?_⟩
  · rw [dword,gt,gg,gf,gd,gc,gb,ga]; exact radix
  · rw [gt,gg,gf,gd,gc,gb,ga]; exact cNext src pt.mem

structure SizeBody (s t : X86.State σ) (ans : Option Nat) : Prop where
  walk : CheckedPath s t (Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat ∧
      Launch.Machine.srcEnd ≤ (gpr s 2).toNat)
  here : At t 0x2339
  sp : stackPtr t = stackPtr s
  saved : gpr t 13 = gpr s 13
  result : dword t 12 = passedSize ans
  patch : ∃ u, Binary.Change s u ((stackPtr s).toNat-16) (stackPtr s).toNat ∧
    WroteSize u t (gpr s 2) ans

variable [Separate σ]

theorem sizeStore (h : NumberResult s ans) (w : DataWritable s (gpr s 3) 4)
    (high : Launch.Machine.textEnd ≤ (gpr s 3).toNat) :
    ∃ t, CheckedPath s t (Launch.Machine.srcEnd ≤ (gpr s 3).toNat) ∧ At t 0x2339 ∧ stackPtr t = stackPtr s ∧
      gpr t 13 = gpr s 13 ∧ dword t 12 = passedSize ans ∧ WroteSize s t (gpr s 3) ans := by
  cases ans with
  | none =>
    obtain ⟨t,p,z⟩ := h
    exact ⟨t,.fixed p.safe,p.toAt,p.rsp,p.fixed 13 (by decide),z,p.mem⟩
  | some n =>
    obtain ⟨a,pa,val,small⟩ := h
    have out : gpr a 3 + 0 = gpr s 3 := by rw [pa.fixed 3 (by decide)]; exact BitVec.add_zero _
    have raw : dword a 6 = BitVec.ofNat 32 n := by
      apply BitVec.eq_of_toNat_eq
      rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold bodyMax at small; omega)]
    have wr : DataWritable a (gpr s 3) 4 := w.of_external_eq pa.mem
    obtain ⟨b,pb,st⟩ := pa.toAt.store (op := op232c pa.wide) 0x232e (gpr s 3)
      (dword a 6) wr high (pinned232c pa.wide)
      ⟨pa.ip,by rw [← out] at wr; exact wr⟩ rfl (by rw [← out]; rfl)
    have edge := CertStep.ofStep pa.toAt (op232c pa.wide)
      ⟨pa.ip,by rw [← out] at wr; exact wr⟩ (pinned232c pa.wide)
      (by decide) (by rw [pb.ip]; decide) st.next
    obtain ⟨c,pc,gc⟩ := (ProtectedPath.start pb).edit (op := op232e pa.wide) 0x2334 12
      1 (pinned232e pa.wide) pb.ip rfl rfl
    obtain ⟨t,pt,gt,_⟩ := pc.plain (op := op2334 pa.wide) 0x2339
      (pinned2334 pa.wide) pc.ip rfl rfl
    have checked : CheckedPath s t (Launch.Machine.srcEnd ≤ (gpr s 3).toNat) :=
      ⟨pa.walk.join (.cons edge pt.walk),fun room =>
        (pa.safe.join (stackStep edge pb.ip st.change room)).join pt.safe⟩
    refine ⟨t,checked,pt.toAt,?_,?_,
      by rw [dword,gt,gc]; rfl,?_,?_,small⟩
    · change gpr t 4 = gpr s 4
      rw [gt,gc,st.regs]; exact pa.rsp
    · rw [gt,gc,st.regs]; exact pa.fixed 13 (by decide)
    · rw [pt.mem,st.mem,raw,pa.mem]
    · rw [pt.mem,readBack st rfl (by decide),val]

theorem sizeBody (h : Saved s 0x22a9 2 vs) (src : CStringAt s (gpr s 7) xs)
    (low : (gpr s 7).toNat + xs.length + 17 ≤ (stackPtr s).toNat)
    (pos : 0 < (dword s 6).toNat) (w : DataWritable s (gpr s 2) 4)
    (high : Launch.Machine.textEnd ≤ (gpr s 2).toNat) :
    ∃ t, SizeBody s t (sizeOfField xs (dword s 6).toNat) := by
  obtain ⟨a,pa,ka,zero⟩ := nonemptySize (savedAt h) src
  have sp : stackPtr a = stackPtr s := ka 4 (by decide)
  cases xs with
  | nil =>
    rw [sizeOfField,ite_eq_left (Or.inl rfl)]
    exact ⟨a,.fixed pa.safe,pa.toAt,sp,ka _ (by decide),zero,a,.still pa.mem,rfl⟩
  | cons x xs =>
    rw [ite_eq_right (List.cons_ne_nil _ _)] at pa
    have srcA : CStringAt a (gpr a 7) (x :: xs) := by
      rw [ka 7 (by decide)]; exact cMove src pa.mem
    obtain ⟨b,m⟩ := measure pa.toAt (h.bank.same sp pa.mem) srcA
      (by rw [sp,ka 7 (by decide)]; exact low)
    have ch := m.change
    rw [sp] at ch
    have patch := (Binary.Change.still pa.mem).then ch
    have walk : CheckedPath s b (Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat ∧
      Launch.Machine.srcEnd ≤ (gpr s 2).toNat) := by
      refine ⟨pa.walk.join m.walk.cert,fun ok => pa.safe.join (m.walk.guarded ?_)⟩
      rw [sp]
      exact ok.1
    have sp' := m.rsp.trans sp
    have saved := (m.saved 13 (by decide)).trans (ka 13 (by decide))
    have here := m.here
    by_cases big : (x :: xs).length > 10
    · rw [ite_eq_left big] at here
      rw [sizeOfField,ite_eq_left (Or.inr big)]
      exact ⟨b,walk,here,sp',saved,by rw [dword,m.saved 12 (by decide)]; exact zero,
        b,patch,rfl⟩
    rw [ite_eq_right big] at here
    rw [sizeOfField,ite_eq_right (not_or.mpr ⟨List.cons_ne_nil _ _,big⟩)]
    have str : CStringAt b (gpr b 15) (x::xs) := by
      rw [m.ptr,ka 7 (by decide)]
      have cap := (stackPtr s).isLt
      exact ⟨src.src.move patch (by rw [List.length_append,List.length_singleton]; omega)
        (by omega),src.clean⟩
    have digits := sizeStart here (by rw [m.base,ka.dword 6 (by decide)]) pos str
    have out := m.out.trans (ka 2 (by decide))
    obtain ⟨t,path,pt,st,kt,res,store⟩ := sizeStore digits
      (by rw [out]; exact patch.write w) (by rw [out]; exact high)
    rw [out] at store
    have checked : CheckedPath s t (Launch.Machine.srcEnd + 16 ≤ (stackPtr s).toNat ∧
      Launch.Machine.srcEnd ≤ (gpr s 2).toNat) :=
      ⟨walk.cert.join path.cert,fun ok => (walk.guarded ok).join
        (path.guarded (by rw [out]; exact ok.2))⟩
    exact ⟨t,checked,pt,st.trans sp',kt.trans saved,res,b,patch,store⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
