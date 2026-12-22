import Harness.Proofs.ServiceHistoryParserCall

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {dest end_ : Nat} {p : Word} {out : Option Bytes}

def Scratch (s : X86.State σ) (j : Nat) :=
  Below s 320 j ∧ (j < (stackPtr s).toNat-120 ∨ (stackPtr s).toNat-64 ≤ j)

structure Flow (s t u : X86.State σ) (pc : Nat) : Prop
    extends Guarded .send code s u pc where
  writes : Delta t.external u.external (Scratch s)
  rbx : gpr u 3 = gpr t 3
  r14 : gpr u 14 = gpr t 14

theorem beginFlow (h : Guarded .send code s t pc) : Flow s t t pc :=
  ⟨h,.refl,rfl,rfl⟩

theorem Flow.join (h : Flow s t u pc) (next : Flow s u a j) : Flow s t a j :=
  ⟨next.toGuarded,h.writes.trans next.writes,next.rbx.trans h.rbx,next.r14.trans h.r14⟩

theorem Flow.step (h : Flow s t u pc) (p : Cursor code u a j)
    (sp : gpr a 4 = gpr u 4) (bp : gpr a 5 = gpr u 5)
    (bx : gpr a 3 = gpr u 3) (len : gpr a 14 = gpr u 14) : Flow s t a j :=
  ⟨h.toGuarded.move p sp bp,p.mem.symm ▸ h.writes,bx.trans h.rbx,len.trans h.r14⟩

theorem Flow.sameRegs (h : Flow s t u pc) (p : Cursor code u a j) (g : gpr a = gpr u) :
    Flow s t a j := h.step p (by rw [g]) (by rw [g]) (by rw [g]) (by rw [g])

theorem Flow.libStep (h : Flow s t u pc) (call : CallResult code u a j (Below u n))
    (small : n ≤ 200 := by decide) : Flow s t a j := by
  have pos : (stackPtr u).toNat = (stackPtr s).toNat - 120 := h.region
  exact ⟨h.toGuarded.lib call small,
    h.writes.trans (call.delta.widen (by unfold Scratch Below; intros; omega)),
    (call.saved 3 (by decide)).trans h.rbx,(call.saved 14 (by decide)).trans h.r14⟩

theorem Flow.parse (h : Flow s t u pc) (done : ParsedAt s u a j end_ out) :
    Flow s t a j := by
  have pos : (stackPtr u).toNat = (stackPtr s).toNat - 120 := h.region
  have ptr := curPos h.toWork
  have depth : Space s 320 := h.space
  unfold Space at depth
  exact ⟨done.toGuarded,h.writes.trans (done.call.delta.widen
    (by unfold ParseWrites Scratch Below Span; intros; omega)),
    (done.call.saved 3 (by decide)).trans h.rbx,(done.call.saved 14 (by decide)).trans h.r14⟩

theorem Flow.fields (h : Flow s t u pc) (old : Fields t.external state) :
    Fields u.external state := stackFields h.toWork old (h.writes.widen (fun _ v => v.1))

theorem Flow.put [Separate σ] (h : Flow s t u pc) {value : BitVec n} (w : PutBlock u a j x value)
    (owned : LocalSlot .send s x (n/8))
    (pos : (stackPtr s).toNat - 64 ≤ x.toNat)
    (whole : n % 8 = 0 := by decide) (sz : n ≤ 128 := by decide) :
    Flow s t a j ∧ Delta u.external a.external (Span x (n/8)) ∧
      memLoad a.external x n = value := by
  obtain ⟨ha,d,v⟩ := h.localStore w owned whole sz
  unfold LocalSlot at owned
  exact ⟨⟨ha,h.writes.trans (d.widen (by unfold Scratch Below Span; intros; omega)),
    by rw [w.regs,h.rbx],by rw [w.regs,h.r14]⟩,d,v⟩

theorem Flow.putPtr [Separate σ] (h : Flow s t u pc) (w : PutBlock u a j (cur s) x) :
    Flow s t a j ∧ memLoad a.external (cur s) 64 = x := by
  obtain ⟨ha,_,v⟩ := h.put w (curSlot h.toWork) (by rw [curPos h.toWork]; exact Nat.le_refl _)
  exact ⟨ha,v⟩

theorem Flow.putLen [Separate σ] (h : Flow s t u pc) {v : BitVec 32}
    (w : PutBlock u a j (cur s+8) v) (ptr : memLoad u.external (cur s) 64 = x) :
    Flow s t a j ∧ memLoad a.external (cur s) 64 = x ∧ memLoad a.external (cur s+8) 32 = v := by
  have p := curPos h.toWork
  have q := remPos h.toWork
  have room : Space s 320 := h.space
  unfold Space at room
  obtain ⟨ha,d,eq⟩ := h.put w (remSlot h.toWork) (by omega)
  exact ⟨ha,(d.load _ _ (by omega) (by unfold Span; intros; omega)).trans ptr,eq⟩

theorem writeCur (h : Work .send code s t pc) : DataWritable t (cur s) 8 :=
  h.saved.live.write (h.slot (curSlot h))

theorem writeRem (h : Work .send code s t pc) : DataWritable t (cur s+8) 4 :=
  h.saved.live.write (h.slot (remSlot h))

theorem Flow.tailView (_h : Flow s t u pc) (view : ReturnedView u.external (cur s)
    (p.toNat + xs.length) (some tail)) (eq : xs = ys ++ tail)
    (src : View m (cur s) p xs) : View u.external (cur s) (bump p ys.length) tail := by
  obtain ⟨q,v,stop⟩ := view tail rfl
  have len := src.query
  rw [eq,List.length_append] at len stop
  have same : q = bump p ys.length := by
    rw [← BitVec.toNat_inj,addr _ _ (by omega)]; omega
  rw [← same]; exact v

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem dropLen (a b : Nat) : word32 (a+b) + -word32 a = word32 b := by
  unfold Controller.word32
  rw [BitVec.ofNat_add,BitVec.add_comm,← BitVec.add_assoc,BitVec.add_comm (-_),← BitVec.sub_eq_add_neg,BitVec.sub_self,BitVec.zero_add]

theorem dropWide (a b : Nat) : word (a+b) + -word a = word b := by
  unfold Controller.word
  rw [BitVec.ofNat_add,BitVec.add_comm,← BitVec.add_assoc,BitVec.add_comm (-_),← BitVec.sub_eq_add_neg,BitVec.sub_self,BitVec.zero_add]

theorem shrink (i : Nat) : (word i).setWidth 32 = word32 i := by
  unfold Controller.word Controller.word32; rw [BitVec.setWidth_ofNat_of_le (by decide)]

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
