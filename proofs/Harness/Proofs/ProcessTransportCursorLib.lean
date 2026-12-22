import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceElfUlib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open ToolsArgs (Returned LibLayout LibMemory libSpill CStringAt WriteLayout CopyInput
  writePrefix CompareResult octetEq countNonzero readFirst)
open JobChannel.Controller.UTF8
open JobChannel.Controller (word32 natWord32 octet_wide)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable [zone : SiteScope]
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open ServiceElf.Ulib

variable {c : Region} {i j k : Nat} {after : σ} {xs : Bytes}

theorem certRecord {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : Binary.Site c s i)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (step : stepTo s t) (safe : SafeEdge i t.RIP)
    (lo : i < 0x4c6e := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (site : SiteAt i bs.length s pre := by transport_site) : CertStep s t :=
  ⟨step,h.ready,ToolsArgs.certifyAt i bs run exactly,h.rip,pin,ok,h.part bs base bytes,lo,site,safe⟩

structure CertCursor (c : Region) (origin s : X86.State σ) (i : Nat) : Prop
    extends Binary.Cursor c origin s i where
  cert : CertWalk origin s

theorem CertCursor.start (h : Binary.Site c s i) : CertCursor c s s i := ⟨h.start,.nil _⟩

theorem certExec {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : CertCursor c origin s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by first | decide | split <;> decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (site : SiteAt i bs.length s pre := by transport_site) :
    ∃ t, CertCursor c origin t j ∧ (op s).Holds s t := by
  have code := h.toSite.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  have edge := certRecord h.toSite run exactly ok base bytes step
    (by rw [e.rip,dest]; exact safe) lo pin site
  refine ⟨t,⟨⟨⟨r,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,
    h.route.join (.cons (by rw [Member,h.rip]; exact range) step (.nil _)),eq.trans h.mem⟩,h.cert.join (.one edge)⟩,e⟩

variable [DataModel σ] [StackModel σ]

structure CertLibAt (c : Region) (s t : X86.State σ) (i : Nat) (m : σ) : Prop
    extends Binary.Site c t i where
  path : LocalPath c s t
  cert : CertWalk s t
  mem : t.external = m
  sp : stackPtr t = pushAddr s
  saved : ∀ j ∈ ([3,12,13,14,15] : List Reg), gpr t j = gpr s j

omit [StackModel σ] [DataModel σ] in
theorem CertLibAt.move (h : CertLibAt c s t i after) (p : CertCursor c t u j)
    (eq : ∀ r ∈ libFixed, gpr u r = gpr t r) : CertLibAt c s u j after := by
  refine ⟨p.toSite,h.path.join p.route,h.cert.join p.cert,p.mem.trans h.mem,(eq 4 (by decide)).trans h.sp,?_⟩
  intro r hr
  have incl : ∀ x ∈ ([3,12,13,14,15] : List Reg), x ∈ libFixed := by decide
  exact (eq r (incl r hr)).trans (h.saved r hr)

theorem certLibEnter (h : Binary.Site c s i) (l : LibLayout c s) (next pc : Nat)
    (mov : ∀ {a : X86.State σ}, CertCursor c a a next →
      ∃ b, CertCursor c a b pc ∧ gpr b = setReg (gpr a) 5 (gpr a 4))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0x55])
    (dest : pcAt i + 1 = pcAt next)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide) (safe : SafeEdge i (pcAt next) := by decide)
    (pin : Slice image i [0x55] := by exact sectionAt (by decide +kernel))
    (push : siteAccess i = .push := by rfl)
    (size : siteLength i = 1 := by rfl)
    (region : CallbackSite (pcAt i) := by decide)
    (notPost : i ≠ 0x1a82 := by decide)
    (allowed : SiteScope.allowed i := by transport_allowed) :
    ∃ t, CertLibAt c s t pc (libSpill s) ∧ ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
  obtain ⟨a,w⟩ := h.pushReg l.room next 5 1
    (push_r64_effect_step_data (pcAt i) 0x55 (by decide))
    (push_r64_effect_exact_data (pcAt i) 0x55 (by decide)) base bytes dest
  have step := certRecord h
    (push_r64_effect_step_data (pcAt i) 0x55 (by decide))
    (push_r64_effect_exact_data (pcAt i) 0x55 (by decide))
    ⟨h.rip,l.room⟩ base bytes w.step (by rw [w.rip]; exact safe) lo pin
    ⟨size,by decide,by rw [push]; exact fun hp => OperandBytes.write hp.2,region,allowed,notPost⟩
  have site : Binary.Site c a next := ⟨w.ready,w.rip,h.wide,l.code a w.mem⟩
  obtain ⟨t,p,g⟩ := mov (CertCursor.start site)
  have keep : ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
    intro r n m; rw [g,setReg,ite_eq_right m]; exact w.keep r (by simpa using n)
  refine ⟨t,⟨p.toSite,.cons (by rw [Member,h.rip]; exact range) w.step p.route,.cons step p.cert,
    p.mem.trans w.mem,?_,?_⟩,keep⟩
  · change gpr t 4 = _; rw [g]; exact w.sp
  · intro r hr
    have free : ∀ x ∈ ([3,12,13,14,15] : List Reg), x ≠ 4 ∧ x ≠ 5 := by decide
    exact keep r (free r hr).1 (free r hr).2

theorem certLibLeave (safe : SafeReturn (stackTop s)) (h : CertLibAt c s t i after) (l : LibMemory c s after) (j : Nat)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0x5d])
    (dest : pcAt i + 1 = pcAt j)
    (retBase : pcAt c.base + BitVec.ofNat 64 (j-c.base) = pcAt j)
    (retByte : (c.bytes.drop (j-c.base)).take 1 = [0xc3])
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (last : (pcAt c.base).toNat ≤ (pcAt j).toNat ∧
      (pcAt j).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide) (lo' : j < 0x4c6e := by decide)
    (no : SafeEdge i (pcAt j) := by decide)
    (pin : Slice image i [0x5d] := by exact sectionAt (by decide +kernel))
    (endPin : Slice image j [0xc3] := by exact sectionAt (by decide +kernel))
    (popAt : siteAccess i = .pop := by rfl) (retAt : siteAccess j = .ret := by rfl)
    (size : siteLength i = 1 := by rfl) (retSize : siteLength j = 1 := by rfl)
    (region : CallbackSite (pcAt i) := by decide) (retRegion : CallbackSite (pcAt j) := by decide)
    (notPost : i ≠ 0x1a82 := by decide)
    (allowed : SiteScope.allowed i := by transport_allowed)
    (retNotPost : j ≠ 0x1a82 := by decide)
    (retAllowed : SiteScope.allowed j := by transport_allowed) :
    ∃ u, Returned c s u after (gpr t 0) ∧ CertWalk s u := by
  obtain ⟨slot,val,ra,tar⟩ := l.slot t h.mem
  have top : stackTop t = gpr s 5 := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.sp,val]
  obtain ⟨d,rd,ip,pop⟩ := h.toSite.popReg (by rw [h.sp]; exact slot) j 5 1
    (pop_r64_effect_step_data (pcAt i) 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data (pcAt i) 0x5d (by decide)) base bytes dest
  have sp : stackPtr d = stackPtr s := by rw [pop.rsp,h.sp,pushAddr]; exact BitVec.sub_add_cancel _ _
  have target : stackTop d = stackTop s := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pop.mem,sp,tar]
  have ds : Binary.Site c d j := ⟨rd,ip,h.wide,CodeIn.of_external_eq pop.mem h.text⟩
  obtain ⟨u,r⟩ := ret ds (by rw [sp]; exact ra.of_external_eq pop.mem)
    (by rw [target]; exact l.target) retBase retByte
  have leave := certRecord h.toSite
    (pop_r64_effect_step_data (pcAt i) 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data (pcAt i) 0x5d (by decide))
    ⟨h.rip,by rw [h.sp]; exact slot⟩ base bytes pop.step (by rw [ip]; exact no) lo pin
    ⟨size,by decide,by rw [popAt]; exact fun hp => OperandBytes.read hp.2,region,allowed,notPost⟩
  have back := certRecord ds (ret_effect_step_data (pcAt j)) (ret_effect_exact_data (pcAt j))
    ⟨⟨ip,by rw [sp]; exact ra.of_external_eq pop.mem⟩,by rw [target]; exact l.target⟩
    retBase retByte r.step (by rw [r.rip,target]; exact safe.edge j) lo' endPin
    ⟨retSize,by decide,by rw [retAt]; exact fun hp => ⟨OperandBytes.read hp.1.2,hp.2⟩,retRegion,retAllowed,retNotPost⟩
  have path := h.path.join (u := u) (.cons (by rw [Member,h.rip]; exact range) pop.step
       (.cons (by rw [Member,ip]; exact last) r.step (.nil _)))
  refine ⟨u,⟨.start path,r.rip.trans target,r.ready,by rw [r.rsp,sp],r.mem.trans (pop.mem.trans h.mem),
    ?_,(r.keep 0 (by decide)).trans (pop.keep 0 (by decide))⟩,h.cert.join (.cons leave (.one back))⟩
  intro x hx
  obtain ⟨notsp,other⟩ := (show ∀ j ∈ preserved, j ≠ 4 ∧
    (j = 5 ∨ j ∈ ([3,12,13,14,15] : List Reg)) by decide) x hx
  rw [r.keep x (by simpa using notsp)]
  by_cases isbp : x = 5
  · subst x; exact pop.set.trans top
  · rw [pop.keep x (by simp; exact ⟨notsp,isbp⟩),h.saved x (other.resolve_left isbp)]

omit [StackModel σ] [DataModel σ] in
theorem CertLibAt.scratch (h : CertLibAt c s t i after) (p : CertCursor c t u j)
    (eq : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 6 → r ≠ 7 → r ≠ 8 → gpr u r = gpr t r) :
    CertLibAt c s u j after := by
  apply h.move p
  intro r hr
  simp only [libFixed,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with a | a | a | a | a | a <;> subst r <;> apply eq <;> decide

structure CertWriteAt (c : Region) (s t : X86.State σ) (xs : Bytes) (i k : Nat) : Prop
    extends CertLibAt c s t i (writePrefix s xs k) where
  dest : gpr t 0 = gpr s 7
  src : gpr t 6 = gpr s 6
  idx : gpr t 1 = BitVec.ofNat 64 k
  len : gpr t 2 = BitVec.ofNat 64 xs.length

omit [StackModel σ] in
theorem CertWriteAt.put {r : Reg} (h : CertWriteAt c s t xs i k)
    (l : WriteLayout c s xs) (lt : k < xs.length)
    (byte : octet t r = (xs[k]?.getD 0).toBitVec)
    (store : Binary.Site c t i → DataWritable t (gpr t 0 + (gpr t 1 <<< 0) + 0) 1 →
      ∃ a, PutBlock t a j (gpr t 0 + (gpr t 1 <<< 0) + 0) (octet t r) ∧ CertStep t a)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ u, CertLibAt c s u j (writePrefix s xs (k+1)) ∧ gpr u = gpr t := by
  have addr : gpr t 0 + (gpr t 1 <<< 0) + 0 = bump (gpr s 7) k := by
    rw [h.dest,h.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨u,w,edge⟩ := store h.toSite (by rw [addr]; exact l.write k lt t h.mem)
  have mem : u.external = writePrefix s xs (k+1) := by
    rw [w.mem,addr,byte,h.mem,writePrefix]
  refine ⟨u,⟨⟨w.ready,w.rip,h.wide,l.text (k+1) lt u mem⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.next (.nil _)),
    h.cert.join (.one edge),mem,?_,?_⟩,w.regs⟩
  · change gpr u 4 = _; rw [w.regs]; exact h.sp
  · rw [w.regs]; exact h.saved

omit [StackModel σ] [DataModel σ] in
theorem certWriteLoop {entry last : Nat}
    (one : ∀ {a : X86.State σ} {q : Nat}, CertWriteAt c s a xs entry q → q < xs.length →
      ∃ b, CertWriteAt c s b xs (if q+1 = xs.length then last else entry) (q+1))
    (h : CertWriteAt c s t xs entry k) (lt : k < xs.length) :
    ∃ u, CertLibAt c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
  suffices go : ∀ n q, q+n+1 = xs.length → ∀ a, CertWriteAt c s a xs entry q →
      ∃ u, CertLibAt c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 from
    go (xs.length-k-1) k (by omega) t h
  intro n
  induction n with
  | zero =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_left (by omega)] at hb
    exact ⟨b,by rw [← len]; exact hb.toCertLibAt,hb.dest⟩
  | succ n ih =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_right (by omega)] at hb
    exact ih (q+1) (by omega) b hb

omit [Bindings] zone in
theorem certCopyBranch {n k : Nat} (lt : k < n) (small : n < 2^64) (first last : Nat) :
    (if !(BitVec.ofNat 64 n == BitVec.ofNat 64 k + 1) then first else last) =
      if k+1 = n then last else first := by
  rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k+1) by rw [BitVec.ofNat_add]; rfl,
    countCompare lt small]
  by_cases ok : k+1 = n
  · rw [decide_eq_true ok.symm,ite_eq_left ok]; rfl
  · rw [decide_eq_false (Ne.symm ok),ite_eq_right ok]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
