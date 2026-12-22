import Harness.Proofs.HighAdmitProtectedOps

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
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open ServiceElf.Ulib
open History.Machine (PrivatePC PrivateCursor Space Writable privateStack privateStill)

variable {c : Region} {i j k : Nat} {after : σ} {xs : Bytes}

variable [DataModel σ] [StackModel σ]

structure ProtectedLibAt (c : Region) (s t : X86.State σ) (i : Nat) (m : σ) : Prop
    extends Binary.Site c t i where
  path : LocalPath c s t
  guard : ProtectedWalk s t
  mem : t.external = m
  sp : stackPtr t = pushAddr s
  saved : ∀ j ∈ ([3,12,13,14,15] : List Reg), gpr t j = gpr s j

omit [StackModel σ] [DataModel σ] in
theorem ProtectedLibAt.move (h : ProtectedLibAt c s t i after) (p : PrivateCursor c t u j)
    (eq : ∀ r ∈ libFixed, gpr u r = gpr t r) : ProtectedLibAt c s u j after := by
  refine ⟨p.toSite,h.path.join p.route,h.guard.join p.secure,p.mem.trans h.mem,(eq 4 (by decide)).trans h.sp,?_⟩
  intro r hr
  have incl : ∀ x ∈ ([3,12,13,14,15] : List Reg), x ∈ libFixed := by decide
  exact (eq r (incl r hr)).trans (h.saved r hr)

theorem protectedLibEnterAbove [Separate σ] (above : Launch.Machine.srcEnd ≤ (pushAddr s).toNat)
    (h : Binary.Site c s i) (l : LibLayout c s) (next pc : Nat)
    (mov : ∀ {a : X86.State σ}, PrivateCursor c a a next →
      ∃ b, PrivateCursor c a b pc ∧ gpr b = setReg (gpr a) 5 (gpr a 4))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0x55])
    (dest : pcAt i + 1 = pcAt next)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide) (safe : SafeEdge i (pcAt next) := by decide)
    (pin : Slice image i [0x55] := by exact sectionAt (by decide +kernel))
    (siteAt : SiteAt i 1 s (DataPushPre (pcAt i)) := by transport_site)
    (away : PrivatePC (pcAt next) := by decide) :
    ∃ t, ProtectedLibAt c s t pc (libSpill s) ∧ ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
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
  obtain ⟨t,p,g⟩ := mov (PrivateCursor.start site)
  have keep : ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
    intro r n m; rw [g,setReg,ite_eq_right m]; exact w.keep r (by simpa using n)
  refine ⟨t,⟨p.toSite,.cons (by rw [Member,h.rip]; exact range) w.step p.route,
    .cons step preserved (away.target w.rip) p.secure,
    p.mem.trans w.mem,?_,?_⟩,keep⟩
  · change gpr t 4 = _; rw [g]; exact w.sp
  · intro r hr
    have free : ∀ x ∈ ([3,12,13,14,15] : List Reg), x ≠ 4 ∧ x ≠ 5 := by decide
    exact keep r (free r hr).1 (free r hr).2

theorem protectedLibEnter [Separate σ] (room : Space s 8)
    (h : Binary.Site c s i) (l : LibLayout c s) (next pc : Nat)
    (mov : ∀ {a : X86.State σ}, PrivateCursor c a a next →
      ∃ b, PrivateCursor c a b pc ∧ gpr b = setReg (gpr a) 5 (gpr a 4))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0x55])
    (dest : pcAt i + 1 = pcAt next)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide) (safe : SafeEdge i (pcAt next) := by decide)
    (pin : Slice image i [0x55] := by exact sectionAt (by decide +kernel))
    (siteAt : SiteAt i 1 s (DataPushPre (pcAt i)) := by transport_site)
    (away : PrivatePC (pcAt next) := by decide) :
    ∃ t, ProtectedLibAt c s t pc (libSpill s) ∧ ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
  refine protectedLibEnterAbove ?_ h l next pc mov base bytes dest range lo safe pin siteAt away
  rw [room.push (by decide)]
  change 0x103ef1000 ≤ _
  unfold Space at room
  omega

theorem protectedLibLeave (away : PrivatePC (stackTop s)) (safe : SafeReturn (stackTop s)) (h : ProtectedLibAt c s t i after) (l : LibMemory c s after) (j : Nat)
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
    ∃ u, Returned c s u after (gpr t 0) ∧ ProtectedWalk s u := by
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
        (.one back (privateStill r.mem) (away.target (r.rip.trans target))))⟩
  intro x hx
  obtain ⟨notsp,other⟩ := (show ∀ j ∈ preserved, j ≠ 4 ∧
    (j = 5 ∨ j ∈ ([3,12,13,14,15] : List Reg)) by decide) x hx
  rw [r.keep x (by simpa using notsp)]
  by_cases isbp : x = 5
  · subst x; exact pop.set.trans top
  · rw [pop.keep x (by simp; exact ⟨notsp,isbp⟩),h.saved x (other.resolve_left isbp)]

omit [StackModel σ] [DataModel σ] in
theorem ProtectedLibAt.scratch (h : ProtectedLibAt c s t i after) (p : PrivateCursor c t u j)
    (eq : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 6 → r ≠ 7 → r ≠ 8 → gpr u r = gpr t r) :
    ProtectedLibAt c s u j after := by
  apply h.move p
  intro r hr
  simp only [libFixed,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with a | a | a | a | a | a <;> subst r <;> apply eq <;> decide

structure ProtectedWriteAt (c : Region) (s t : X86.State σ) (xs : Bytes) (i k : Nat) : Prop
    extends ProtectedLibAt c s t i (writePrefix s xs k) where
  dest : gpr t 0 = gpr s 7
  src : gpr t 6 = gpr s 6
  idx : gpr t 1 = BitVec.ofNat 64 k
  len : gpr t 2 = BitVec.ofNat 64 xs.length

def CopyArea (x : Word) : Prop :=
  (0x10002f280 ≤ x.toNat ∧ x.toNat + 1 ≤ 0x100060130) ∨
  (0x100160390 ≤ x.toNat ∧ x.toNat + 1 ≤ 0x100de79a4) ∨
  Launch.Machine.srcEnd ≤ x.toNat

omit [Bindings] in
theorem CopyArea.writable {x : Word} (ok : Writable x 1) : CopyArea x := by
  unfold Writable at ok
  unfold CopyArea Launch.Machine.srcEnd
  omega

omit [StackModel σ] in
theorem CopyArea.keep {x : Word} (ok : CopyArea x)
    (ch : Binary.Change t u x.toNat (x.toNat + 1)) : ProtectedWrite t u := by
  unfold CopyArea Launch.Machine.srcEnd at ok
  refine ⟨Code.preserve ch ?_ ?_,.outside ch (by omega)⟩
  · change x.toNat + 1 ≤ 0x100de79a4 ∨ 0x100de7db0 ≤ x.toNat
    omega
  · change x.toNat + 1 ≤ 0x103ef0000 ∨ 0x103ef1000 ≤ x.toNat
    omega

omit [StackModel σ] in
theorem ProtectedWriteAt.putGuarded [Separate σ] {r : Reg} (h : ProtectedWriteAt c s t xs i k)
    (l : WriteLayout c s xs) (lt : k < xs.length)
    (dest : ∀ {u : X86.State σ}, Binary.Change t u (bump (gpr s 7) k).toNat
      ((bump (gpr s 7) k).toNat + 1) → ProtectedWrite t u)
    (byte : octet t r = (xs[k]?.getD 0).toBitVec)
    (store : Binary.Site c t i → DataWritable t (gpr t 0 + (gpr t 1 <<< 0) + 0) 1 →
      ∃ a, PutBlock t a j (gpr t 0 + (gpr t 1 <<< 0) + 0) (octet t r) ∧ CertStep t a)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedLibAt c s u j (writePrefix s xs (k+1)) ∧ gpr u = gpr t := by
  have addr : gpr t 0 + (gpr t 1 <<< 0) + 0 = bump (gpr s 7) k := by
    rw [h.dest,h.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨u,w,edge⟩ := store h.toSite (by rw [addr]; exact l.write k lt t h.mem)
  have ok : ProtectedWrite t u := dest (by rw [← addr]; exact w.change)
  have mem : u.external = writePrefix s xs (k+1) := by
    rw [w.mem,addr,byte,h.mem,writePrefix]
  refine ⟨u,⟨⟨w.ready,w.rip,h.wide,l.text (k+1) lt u mem⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.next (.nil _)),
    h.guard.join (.one edge ok (away.target w.rip)),mem,?_,?_⟩,w.regs⟩
  · change gpr u 4 = _; rw [w.regs]; exact h.sp
  · rw [w.regs]; exact h.saved

omit [StackModel σ] [DataModel σ] in
theorem protectedWriteLoop {entry last : Nat}
    (one : ∀ {a : X86.State σ} {q : Nat}, ProtectedWriteAt c s a xs entry q → q < xs.length →
      ∃ b, ProtectedWriteAt c s b xs (if q+1 = xs.length then last else entry) (q+1))
    (h : ProtectedWriteAt c s t xs entry k) (lt : k < xs.length) :
    ∃ u, ProtectedLibAt c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
  suffices go : ∀ n q, q+n+1 = xs.length → ∀ a, ProtectedWriteAt c s a xs entry q →
      ∃ u, ProtectedLibAt c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 from
    go (xs.length-k-1) k (by omega) t h
  intro n
  induction n with
  | zero =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_left (by omega)] at hb
    exact ⟨b,by rw [← len]; exact hb.toProtectedLibAt,hb.dest⟩
  | succ n ih =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_right (by omega)] at hb
    exact ih (q+1) (by omega) b hb

end JobChannel.HTTPS.Agent.ServiceElf.Transport
