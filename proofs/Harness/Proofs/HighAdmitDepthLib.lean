import Harness.Proofs.HighAdmitStableLib
import Harness.Proofs.ProcessScrubDepthWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.CopyDepth
open ToolsArgs (Returned LibLayout LibMemory libSpill WriteLayout writePrefix)
open JobChannel.Controller.UTF8
open JobChannel.Controller (word32 natWord32 octet_wide)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open ServiceElf.Ulib
open History.Machine (PrivatePC privateStack privateStill)

variable {c : Region} {i j k : Nat} {after : σ} {xs : Bytes}

variable {top : Nat}

structure CopyCursor (top : Nat) (c : Region) (origin s : X86.State σ) (i : Nat) : Prop
    extends StableCursor top c origin s i where
  depth : DepthWalk top origin s
  bound : (stackPtr s).toNat ≤ top

theorem CopyCursor.start (h : Binary.Site c s i) (bound : (stackPtr s).toNat ≤ top) :
    CopyCursor top c s s i :=
  ⟨StableCursor.start h,.nil _,bound⟩

theorem stepAt {bs : Bytes} {op : X86.State σ → X86Proofs.Effect} {pre : X86.State σ → Prop}
    (h : CopyCursor top c origin s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (keep : Component.reg 4 ∉ (op s).components := by exact of_decide_eq_true rfl)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by first | decide | split <;> decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (site : SiteAt i bs.length s pre := by transport_site)
    (away : PrivatePC (pcAt j) := by first | decide | split <;> decide) :
    ∃ t, CopyCursor top c origin t j ∧ (op s).Holds s t := by
  have code := h.toSite.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  have edge := certRecord h.toSite run exactly ok base bytes step
    (by rw [e.rip,dest]; exact safe) lo pin site
  have path := h.secure.join (.one edge (privateStill eq) (away.target (e.rip.trans dest)))
  have p : Binary.Cursor c origin t j :=
    ⟨⟨r,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,
      h.route.join (.cons (by rw [Member,h.rip]; exact range) step (.nil _)),eq.trans h.mem⟩
  have sp : stackPtr t = stackPtr s := e.agrees.agree (.reg 4) keep rfl
  exact ⟨t,⟨⟨⟨⟨p,path.walk⟩,path⟩,h.stable.join (.still step eq)⟩,
    h.depth.join (.one step h.bound),by rw [sp]; exact h.bound⟩,e⟩

variable [DataModel σ] [StackModel σ]

structure CopyAt (top : Nat) (c : Region) (s t : X86.State σ) (i : Nat) (m : σ) : Prop
    extends StableLibAt top c s t i m where
  depth : DepthWalk top s t
  bound : (stackPtr t).toNat ≤ top

omit [StackModel σ] [DataModel σ] in
theorem CopyAt.scratch (h : CopyAt top c s t i after) (p : CopyCursor top c t u j)
    (eq : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 6 → r ≠ 7 → r ≠ 8 → gpr u r = gpr t r) :
    CopyAt top c s u j after :=
  ⟨h.toStableLibAt.scratch p.toStableCursor eq,h.depth.join p.depth,p.bound⟩

theorem enter [Separate σ] (above : Launch.Machine.srcEnd ≤ (pushAddr s).toNat)
    (low : 8 ≤ (stackPtr s).toNat) (high : (stackPtr s).toNat ≤ top)
    (h : Binary.Site c s i) (l : LibLayout c s) (next pc : Nat)
    (mov : ∀ {a : X86.State σ}, CopyCursor top c a a next →
      ∃ b, CopyCursor top c a b pc ∧ gpr b = setReg (gpr a) 5 (gpr a 4))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0x55])
    (dest : pcAt i + 1 = pcAt next)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide) (safe : SafeEdge i (pcAt next) := by decide)
    (pin : Slice image i [0x55] := by exact sectionAt (by decide +kernel))
    (siteAt : SiteAt i 1 s (DataPushPre (pcAt i)) := by transport_site)
    (away : PrivatePC (pcAt next) := by decide) :
    ∃ t, CopyAt top c s t pc (libSpill s) ∧ ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
  obtain ⟨a,w⟩ := h.pushReg l.room next 5 1
    (push_r64_effect_step_data (pcAt i) 0x55 (by decide))
    (push_r64_effect_exact_data (pcAt i) 0x55 (by decide)) base bytes dest
  have step := certRecord h
    (push_r64_effect_step_data (pcAt i) 0x55 (by decide))
    (push_r64_effect_exact_data (pcAt i) 0x55 (by decide))
    ⟨h.rip,l.room⟩ base bytes w.step (by rw [w.rip]; exact safe) lo pin
    siteAt
  have ch := Binary.store (s := s) (t := a) (x := pushAddr s) (v := gpr s 5)
    w.mem (Nat.le_trans l.room.low MemoryLayout.limit_le)
  have preserved := privateStack ch above
  have site : Binary.Site c a next := ⟨w.ready,w.rip,h.wide,l.code a w.mem⟩
  have bound : (pushAddr s).toNat + 8 ≤ top := by
    rw [pushAddr,BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; exact low)]
    change (stackPtr s).toNat - 8 + 8 ≤ top
    omega
  have below : (stackPtr a).toNat ≤ top := by rw [w.sp]; omega
  obtain ⟨t,p,g⟩ := mov (CopyCursor.start site below)
  have keep : ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
    intro r n m; rw [g,setReg,ite_eq_right m]; exact w.keep r (by simpa using n)
  have spill : StableWalk top s a := .change w.step ch bound
  refine ⟨t,⟨⟨⟨p.toSite,.cons (by rw [Member,h.rip]; exact range) w.step p.route,
    .cons step preserved (away.target w.rip) p.secure,
    p.mem.trans w.mem,?_,?_⟩,spill.join p.stable⟩,.cons w.step high p.depth,p.bound⟩,keep⟩
  · change gpr t 4 = _; rw [g]; exact w.sp
  · intro r hr
    have free : ∀ x ∈ ([3,12,13,14,15] : List Reg), x ≠ 4 ∧ x ≠ 5 := by decide
    exact keep r (free r hr).1 (free r hr).2

theorem leave (high : (stackPtr s).toNat ≤ top)
    (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s))
    (h : CopyAt top c s t i after) (l : LibMemory c s after) (j : Nat)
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
    (popAt : SiteAt i 1 t (DataPopPre (pcAt i)) := by transport_site)
    (retAt : ∀ a : X86.State σ, SiteAt j 1 a (DataRetPre (pcAt j)) := by intro a; transport_site)
    (middle : PrivatePC (pcAt j) := by decide) :
    ∃ u, Returned c s u after (gpr t 0) ∧ ProtectedWalk s u ∧ StableWalk top s u ∧ DepthWalk top s u := by
  obtain ⟨slot,val,ra,tar⟩ := l.slot t h.mem
  have bp : stackTop t = gpr s 5 := by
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
    popAt
  have back := certRecord ds (ret_effect_step_data (pcAt j)) (ret_effect_exact_data (pcAt j))
    ⟨⟨ip,by rw [sp]; exact ra.of_external_eq pop.mem⟩,by rw [target]; exact l.target⟩
    retBase retByte r.step (by rw [r.rip,target]; exact safe.edge j) lo' endPin
    (retAt d)
  have path := h.path.join (u := u) (.cons (by rw [Member,h.rip]; exact range) pop.step
       (.cons (by rw [Member,ip]; exact last) r.step (.nil _)))
  refine ⟨u,⟨.start path,r.rip.trans target,r.ready,by rw [r.rsp,sp],r.mem.trans (pop.mem.trans h.mem),
    ?_,(r.keep 0 (by decide)).trans (pop.keep 0 (by decide))⟩,h.guard.join
      (.cons leave (privateStill pop.mem) (middle.target ip)
        (.one back (privateStill r.mem) (away.target (r.rip.trans target)))),
    h.stable.join ((StableWalk.still (top := top) pop.step pop.mem).join (.still r.step r.mem)),
    h.depth.join (.cons pop.step h.bound (.one r.step (by rw [sp]; exact high)))⟩
  intro x hx
  obtain ⟨notsp,other⟩ := (show ∀ j ∈ preserved, j ≠ 4 ∧
    (j = 5 ∨ j ∈ ([3,12,13,14,15] : List Reg)) by decide) x hx
  rw [r.keep x (by simpa using notsp)]
  by_cases isbp : x = 5
  · subst x; exact pop.set.trans bp
  · rw [pop.keep x (by simp; exact ⟨notsp,isbp⟩),h.saved x (other.resolve_left isbp)]

structure Writing (top : Nat) (c : Region) (s t : X86.State σ) (xs : Bytes) (i k : Nat) : Prop
    extends CopyAt top c s t i (writePrefix s xs k) where
  dest : gpr t 0 = gpr s 7
  src : gpr t 6 = gpr s 6
  idx : gpr t 1 = BitVec.ofNat 64 k
  len : gpr t 2 = BitVec.ofNat 64 xs.length

omit [StackModel σ] in
theorem Writing.put [Separate σ] {r : Reg} (h : Writing top c s t xs i k)
    (l : WriteLayout c s xs) (lt : k < xs.length)
    (dest : CopyArea (bump (gpr s 7) k))
    (dst : (gpr s 7).toNat + xs.length ≤ top)
    (byte : octet t r = (xs[k]?.getD 0).toBitVec)
    (store : Binary.Site c t i → DataWritable t (gpr t 0 + (gpr t 1 <<< 0) + 0) 1 →
      ∃ a, PutBlock t a j (gpr t 0 + (gpr t 1 <<< 0) + 0) (octet t r) ∧ CertStep t a)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, CopyAt top c s u j (writePrefix s xs (k+1)) ∧ gpr u = gpr t := by
  have addr : gpr t 0 + (gpr t 1 <<< 0) + 0 = bump (gpr s 7) k := by
    rw [h.dest,h.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨u,w,edge⟩ := store h.toSite (by rw [addr]; exact l.write k lt t h.mem)
  have ch : Binary.Change t u (bump (gpr s 7) k).toNat ((bump (gpr s 7) k).toNat + 1) := by
    rw [← addr]; exact w.change
  have bound : (bump (gpr s 7) k).toNat + 1 ≤ top := by
    rw [bump,BitVec.toNat_add,BitVec.toNat_ofNat]
    have index := Nat.mod_le k (2^64)
    have address := Nat.mod_le ((gpr s 7).toNat + k % 2^64) (2^64)
    omega
  have mem : u.external = writePrefix s xs (k+1) := by
    rw [w.mem,addr,byte,h.mem,writePrefix]
  have same : stackPtr u = stackPtr t := by change gpr u 4 = gpr t 4; rw [w.regs]
  refine ⟨u,⟨⟨⟨⟨w.ready,w.rip,h.wide,l.text (k+1) lt u mem⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.next (.nil _)),
    h.guard.join (.one edge (dest.keep ch) (away.target w.rip)),mem,?_,?_⟩,
    h.stable.join (.change w.next ch bound)⟩,h.depth.join (.one w.next h.bound),
    by rw [same]; exact h.bound⟩,w.regs⟩
  · exact same.trans h.sp
  · rw [w.regs]; exact h.saved

omit [StackModel σ] [DataModel σ] in
theorem loop {entry last : Nat}
    (one : ∀ {a : X86.State σ} {q : Nat}, Writing top c s a xs entry q → q < xs.length →
      ∃ b, Writing top c s b xs (if q+1 = xs.length then last else entry) (q+1))
    (h : Writing top c s t xs entry k) (lt : k < xs.length) :
    ∃ u, CopyAt top c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
  suffices go : ∀ n q, q+n+1 = xs.length → ∀ a, Writing top c s a xs entry q →
      ∃ u, CopyAt top c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 from
    go (xs.length-k-1) k (by omega) t h
  intro n
  induction n with
  | zero =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_left (by omega)] at hb
    exact ⟨b,by rw [← len]; exact hb.toCopyAt,hb.dest⟩
  | succ n ih =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_right (by omega)] at hb
    exact ih (q+1) (by omega) b hb

end JobChannel.HTTPS.Agent.ServiceElf.Transport.CopyDepth
