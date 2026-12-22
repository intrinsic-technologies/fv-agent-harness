import Harness.Proofs.HighAdmitReturn

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (ProtectedWalk SafeReturn)
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}
variable {dest end_ : Nat} {p : Word} {out : Option Bytes} {raw : Bytes}

structure ParsedAt (s t u : X86.State σ) (pc end_ : Nat) (out : Option Bytes) : Prop
    extends ProtectedGuarded .send code s u pc where
  call : ProtectedCallResult code t u pc (ParseWrites s t)
  result : gpr u 0 = Eat.verdict out
  view : ReturnedView u.external (cur s) end_ out

theorem parsed [Separate σ] (entry : PrivatePC (pcAt dest)) (h : ProtectedGuarded .send code s t pc) (w : CertPush t a dest (pcAt j))
    (d : Delta t.external a.external (Below t 8)) (loc : gpr t 7 = cur s)
    (exec : ∃ u, Parsed a u end_ out ∧ ProtectedWalk a u) : ∃ u, ParsedAt s t u j end_ out := by
  obtain ⟨u,done,cert⟩ := exec
  have offset := (w.keep 7 (by decide)).trans loc
  have push := h.room.push (by decide)
  have above := congrArg BitVec.toNat w.sp
  have pos := curPos h.toWork
  have ts : (stackPtr t).toNat = (stackPtr s).toNat - 120 := h.region
  have depth : Space s 320 := h.space
  unfold Space at depth
  have mem : Delta t.external u.external (ParseWrites s t) := by
    refine (d.widen (by unfold ParseWrites Below; intros; left; omega)).trans ?_
    exact done.delta.widen (by unfold Writes ParseWrites Below Span; rw [offset]; intros; omega)
  have call : ProtectedCallResult code t u j (ParseWrites s t) := by
    refine ⟨⟨⟨done.back.ready,?_,h.wide,(mem.live h.saved.live).code h.pin⟩,
      (walk_one w.step).join done.back.path,mem,?_,?_⟩,(w.secure h.room (by decide) entry).join cert⟩
    · rw [done.back.rip]; change memLoad a.external (stackPtr a) 64 = _
      rw [w.sp,w.slot]
    · rw [done.back.sp,w.sp,pushAddr,BitVec.sub_add_cancel]
    intro i hi
    have ns := (show ∀ e ∈ preserved, e ≠ 4 by decide) i hi
    rw [done.back.saved i hi,w.keep i (by simpa using ns)]
  have work := h.toProtectedWork.call call (by
    intro i owned; left
    change (stackPtr s).toNat - 320 ≤ i ∧ i < (stackPtr s).toNat - 48
    unfold ParseWrites Below Span at owned
    omega) (mem.zeroWord (by unfold Free ParseWrites Below Span; intros; omega))
  refine ⟨u,h.later work mem ?_,call,done.back.value,?_⟩
  · unfold Free ParseWrites Below Span; intros; omega
  rw [← offset]; exact done.view

variable [Separate σ]

variable [StackModel σ]

theorem callField [helpers : Helpers] {allow : Bool} (h : ProtectedGuarded .send code s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x2a5b (pcAt j))
    (ro : Constants s.external) (v : View t.external (cur s) p xs)
    (loc : gpr t 7 = cur s) (cap : dword t 6 = word32 n) (small : n+1 < 2^32)
    (empty : dword t 2 ≠ 0 ↔ allow = true)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ParsedAt s t u j (p.toNat + xs.length) ((field n allow xs).map Prod.snd) := by
  obtain ⟨a,w⟩ := push h.push
  have args := parserArgs h.toGuarded w.toPushed ro target v loc
  have ret : stackTop a = pcAt j := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [w.sp,w.slot]
  have site : Binary.Site Field.code a 0x2a5b :=
    ⟨w.ready,w.rip,h.wide,args.start.layout.code Field.found⟩
  apply parsed (dest := 0x2a5b) (by decide) h w (callDelta w.toPushed h.room (by decide)) loc
  exact helpers.text.string_field site args (by rw [dword,w.keep 6 (by decide)]; exact cap) small
    (by rw [dword,w.keep 2 (by decide)]; exact empty)
    (by rw [ret]; exact safe) (by rw [ret]; exact away)

theorem callQuote [helpers : Helpers] (h : ProtectedGuarded .send code s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x2f5a (pcAt j))
    (ro : Constants s.external) (v : View t.external (cur s) p xs)
    (loc : gpr t 7 = cur s) (src : Buffer t.external (gpr t 6) raw)
    (lim : (gpr t 6).toNat + raw.length ≤ 0x1008a7744) (len : dword t 2 = word32 raw.length)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ParsedAt s t u j (p.toNat + xs.length) (eat xs (quoted raw)) := by
  obtain ⟨a,w⟩ := push h.push
  have args := parserArgs h.toGuarded w.toPushed ro target v loc
  have ret : stackTop a = pcAt j := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [w.sp,w.slot]
  have site : Binary.Site Quote.code a 0x2f5a :=
    ⟨w.ready,w.rip,h.wide,args.start.layout.code Quote.found⟩
  have d := callDelta w.toPushed h.room (by decide)
  have space := h.room
  unfold Space at space
  apply parsed (dest := 0x2f5a) (by decide) h w d loc
  exact helpers.quote site args (by rw [w.keep 6 (by decide)]; exact lim)
    (by rw [w.keep 6 (by decide)]; exact src.move d (by unfold Below; intros; omega))
    (by rw [dword,w.keep 2 (by decide)]; exact len)
    (by rw [ret]; exact safe) (by rw [ret]; exact away)

end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}
variable {dest end_ : Nat} {p : Word} {out : Option Bytes}

structure Flow (s t u : X86.State σ) (pc : Nat) : Prop
    extends ProtectedGuarded .send code s u pc where
  writes : Delta t.external u.external (Scratch s)
  rbx : gpr u 3 = gpr t 3
  r14 : gpr u 14 = gpr t 14

theorem beginFlow (h : ProtectedGuarded .send code s t pc) : Flow s t t pc :=
  ⟨h,.refl,rfl,rfl⟩

theorem Flow.join (h : Flow s t u pc) (next : Flow s u a j) : Flow s t a j :=
  ⟨next.toProtectedGuarded,h.writes.trans next.writes,next.rbx.trans h.rbx,next.r14.trans h.r14⟩

theorem Flow.step (h : Flow s t u pc) (p : PrivateCursor code u a j)
    (sp : gpr a 4 = gpr u 4) (bp : gpr a 5 = gpr u 5)
    (bx : gpr a 3 = gpr u 3) (len : gpr a 14 = gpr u 14) : Flow s t a j :=
  ⟨h.toProtectedGuarded.move p sp bp,p.mem.symm ▸ h.writes,bx.trans h.rbx,len.trans h.r14⟩

theorem Flow.sameRegs (h : Flow s t u pc) (p : PrivateCursor code u a j) (g : gpr a = gpr u) :
    Flow s t a j := h.step p (by rw [g]) (by rw [g]) (by rw [g]) (by rw [g])

theorem Flow.libStep (h : Flow s t u pc) (call : ProtectedCallResult code u a j (Below u n))
    (small : n ≤ 200 := by decide) : Flow s t a j := by
  have pos : (stackPtr u).toNat = (stackPtr s).toNat - 120 := h.region
  exact ⟨h.toProtectedGuarded.lib call small,
    h.writes.trans (call.delta.widen (by unfold Scratch Below; intros; omega)),
    (call.saved 3 (by decide)).trans h.rbx,(call.saved 14 (by decide)).trans h.r14⟩

theorem Flow.parse (h : Flow s t u pc) (done : ParsedAt s u a j end_ out) :
    Flow s t a j := by
  have pos : (stackPtr u).toNat = (stackPtr s).toNat - 120 := h.region
  have ptr := curPos h.toWork
  have depth : Space s 320 := h.space
  unfold Space at depth
  exact ⟨done.toProtectedGuarded,h.writes.trans (done.call.delta.widen
    (by unfold ParseWrites Scratch Below Span; intros; omega)),
    (done.call.saved 3 (by decide)).trans h.rbx,(done.call.saved 14 (by decide)).trans h.r14⟩

theorem Flow.fields (h : Flow s t u pc) (old : Fields t.external state) :
    Fields u.external state := stackFields h.toWork old (h.writes.widen (fun _ v => v.1))

theorem Flow.source (h : Flow s t u pc) (src : Static t.external x xs) :
    Static u.external x xs := src.below (h.writes.widen (fun _ v => v.1)) (show Space s 320 from h.space)

theorem Flow.put [Separate σ] (h : Flow s t u pc) {value : BitVec n} (w : CertPut u a j x value)
    (owned : LocalSlot .send s x (n/8))
    (pos : (stackPtr s).toNat - 64 ≤ x.toNat)
    (whole : n % 8 = 0 := by decide) (sz : n ≤ 128 := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    Flow s t a j ∧ Delta u.external a.external (Span x (n/8)) ∧
      memLoad a.external x n = value := by
  obtain ⟨ha,d,v⟩ := h.localStore w owned whole sz away
  unfold LocalSlot at owned
  exact ⟨⟨ha,h.writes.trans (d.widen (by unfold Scratch Below Span; intros; omega)),
    by rw [w.regs,h.rbx],by rw [w.regs,h.r14]⟩,d,v⟩

theorem Flow.putPtr [Separate σ] (h : Flow s t u pc) (w : CertPut u a j (cur s) x)
    (away : PrivatePC (pcAt j) := by decide) :
    Flow s t a j ∧ memLoad a.external (cur s) 64 = x := by
  obtain ⟨ha,_,v⟩ := h.put (away := away) w (curSlot h.toWork) (by rw [curPos h.toWork]; exact Nat.le_refl _)
  exact ⟨ha,v⟩

theorem Flow.putLen [Separate σ] (h : Flow s t u pc) {v : BitVec 32}
    (w : CertPut u a j (cur s+8) v) (ptr : memLoad u.external (cur s) 64 = x)
    (away : PrivatePC (pcAt j) := by decide) :
    Flow s t a j ∧ memLoad a.external (cur s) 64 = x ∧ memLoad a.external (cur s+8) 32 = v := by
  have p := curPos h.toWork
  have q := remPos h.toWork
  have room : Space s 320 := h.space
  unfold Space at room
  obtain ⟨ha,d,eq⟩ := h.put (away := away) w (remSlot h.toWork) (by omega)
  exact ⟨ha,(d.load _ _ (by omega) (by unfold Span; intros; omega)).trans ptr,eq⟩

theorem Flow.tailView (_h : Flow s t u pc) (view : ReturnedView u.external (cur s)
    (p.toNat + xs.length) (some tail)) (eq : xs = ys ++ tail)
    (src : View m (cur s) p xs) : View u.external (cur s) (bump p ys.length) tail := by
  obtain ⟨q,v,stop⟩ := view tail rfl
  have len := src.query
  rw [eq,List.length_append] at len stop
  have same : q = bump p ys.length := by
    rw [← BitVec.toNat_inj,addr _ _ (by omega)]; omega
  rw [← same]; exact v

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
