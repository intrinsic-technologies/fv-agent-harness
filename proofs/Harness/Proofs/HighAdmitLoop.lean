import Harness.Proofs.HighAdmitAppend
import Harness.Proofs.HighAdmitFields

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
open JobChannel.Controller (natWord successor)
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
variable {items todo : List Item} {it : Item} {rec_ : Record}

structure Loop (s t : X86.State σ) (pc : Nat) (state : History.State)
    (items : List Item) (proj body xs : Bytes) : Prop extends ProtectedGuarded .send code s t pc where
  args : Entry .send s state (proj ++ xs)
  fit : fits requestMax (proj ++ xs).length
  laterMode : state.mode ≠ .first
  batch : Batch t.external state items body
  base : gpr t 12 = Routine.send.input
  mode : dword t 3 = state.mode.word
  ptr : gpr t 13 = bump Routine.send.input proj.length
  len : dword t 15 = word32 xs.length
  total : dword t 14 = word32 (proj ++ xs).length

theorem Loop.chunk (h : Loop s t pc state items proj body xs) :
    Chunk t.external (bump Routine.send.input proj.length) xs := by
  have sz : (proj ++ xs).length ≤ 0x200000 := h.fit.2
  have q : Chunk t.external Routine.send.input (proj ++ xs) :=
    ⟨by change 0x100de7db0 ≤ 0x100de7db0 ∧ 0x100de7db0 + _ ≤ _; omega,
      (input h.toWork h.args h.fit).data⟩
  exact q.rest

theorem Loop.step (h : Loop s t pc state items proj body xs)
    (hu : ProtectedGuarded .send code s u j)
    (b : Batch u.external state items (body ++ addition rec_)) (split : xs = rec_.json ++ tail)
    (base : gpr u 12 = Routine.send.input) (mode : gpr u 3 = gpr t 3)
    (total : gpr u 14 = gpr t 14)
    (ptr : gpr u 13 = bump (bump Routine.send.input proj.length) rec_.json.length)
    (len : dword u 15 = word32 tail.length) :
    Loop s u j state items (proj ++ rec_.json) (body ++ addition rec_) tail := by
  have eq : proj ++ rec_.json ++ tail = proj ++ xs := by rw [List.append_assoc,←split]
  refine ⟨hu,eq.symm ▸ h.args,eq.symm ▸ h.fit,h.laterMode,b,base,?_,?_,len,?_⟩
  · rw [dword,mode]; exact h.mode
  · rw [List.length_append,bump_add]; exact ptr
  rw [eq,dword,total]; exact h.total

theorem Loop.finish [StackModel σ] [Separate σ] (h : Loop s t 0x2864 state items proj body xs)
    (ro : Constants s.external) : ProtectedReturns .send s (remaining state proj body [] xs) := by
  rw [nilRemaining]
  exact suffix ⟨h.toProtectedGuarded,h.batch.seen,h.batch.hist,fun bad => (h.laterMode bad).elim,
    input h.toWork h.args h.fit,h.fit.2,h.base,h.mode,h.ptr,h.len⟩ ro h.total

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
variable {items todo : List Item} {it : Item}

variable [StackModel σ] [Separate σ]

theorem Loop.item [Helpers] (h : Loop s t 0x2462 state items proj body xs)
    (action : Action t.external i it) (ptr : gpr t 1 = actionPtr i + 12)
    (idx : gpr t 2 = word i) (base : Cell s t.external 12 Routine.send.input)
    (todo : List Item) :
    ProtectedReturns .send s (remaining state proj body (it :: todo) xs) ∨
    ∃ u r tail, matchOne it xs = some (r,tail) ∧
      Loop s u 0x27bc state items (proj ++ r.json) (body ++ addition r) tail ∧
      Locals s u.external i := by
  obtain ⟨a,ha,locals,old,store,tagEq,entry,r12,r13,r15⟩ :=
    saveAction h.toProtectedGuarded action ptr idx base
  have len : dword a 15 = word32 xs.length := by rw [dword,r15]; exact h.len
  have chunk := ha.chunk h.chunk
  have batch := ha.batch h.batch
  cases it with
  | message b =>
    rcases message (i := i) (body := b) ha.toProtectedGuarded state h.args.ro chunk (r13.trans h.ptr) len store with
      ⟨no,fail⟩ | ⟨u,tail,yes,hu,buf,p,n⟩
    · left
      rw [badRemaining (show matchOne (.message b) xs = none by rw [matchOne,no]; rfl)]
      exact fail
    refine .inr ⟨u,.message b,tail,?_,?_,hu.block.locals locals⟩
    · rw [matchOne,yes]; rfl
    apply h.step hu.toProtectedGuarded _ (eat_iff.mp yes) (buf.trans (r12.trans h.base))
      (hu.rbx.trans ha.rbx) (hu.r14.trans ha.r14) p n
    rw [addition,List.append_nil]
    exact hu.block.batch batch
  | call cmd =>
    rcases callMatch ha.toProtectedGuarded state h.args.ro h.args.tools old store entry tagEq chunk
      (r13.trans h.ptr) len with ⟨no,fail⟩ | ⟨b,r,tail,x,yes,hb,split,slot,src,finalPtr,p,n⟩
    · left; rw [badRemaining no]; exact fail
    have prior := hb.batch batch
    obtain ⟨c,hc,from_,used,size,saved,endPtr,leftCount,_⟩ :=
      appendSize hb.toProtectedGuarded prior slot src finalPtr
    by_cases fit : body.length + (addition r).length ≤ 0x400000
    case neg =>
      left
      rw [ite_eq_right fit] at hc
      rw [nextRemaining yes,overflow h.laterMode (by rw [List.length_append]; omega)]
      exact reject hc.toProtectedGuarded
    rw [ite_eq_left fit] at hc
    obtain ⟨u,hu,batch',local_,buf,ptr',size',mode,total⟩ := appendCopy hc.toProtectedGuarded
      (hc.block.batch prior) (hc.block.locals (hb.locals locals))
      (xs := addition r) (by rw [from_]; exact hc.chunk src) used size saved fit
    refine .inr ⟨u,r,tail,yes,h.step hu batch' split buf ?_ ?_ ?_ ?_,local_⟩
    · rw [mode,hc.rbx,hb.rbx,ha.rbx]
    · rw [total,hc.r14,hb.r14,ha.r14]
    · rw [ptr',endPtr,p]
    rw [dword,size',leftCount]; exact n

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
variable {items todo : List Item} {it : Item} {slots : List Nat}

theorem Loop.pass (h : Loop s t pc state items proj body xs) (b : Block s t u j slots)
    (base : gpr u 12 = gpr t 12) (p : gpr u 13 = gpr t 13) (n : gpr u 15 = gpr t 15) :
    Loop s u j state items proj body xs :=
  ⟨b.toProtectedGuarded,h.args,h.fit,h.laterMode,b.batch h.batch,base.trans h.base,
    by rw [dword,b.rbx]; exact h.mode,p.trans h.ptr,by rw [dword,n]; exact h.len,
    by rw [dword,b.r14]; exact h.total⟩

theorem Loop.jump (h : Loop s t 0x27bc state items proj body xs) (cells : Locals s t.external i)
    (idx : i < items.length) :
    ∃ u, Loop s u (if i+1 < items.length then 0x2462 else 0x27db) state items proj body xs ∧
      gpr u 1 = actionPtr (i+1) + 12 ∧ gpr u 2 = word (i+1) ∧
      Cell s u.external 12 Routine.send.input := by
  obtain ⟨a,pa,ga⟩ := at27bc (PrivateCursor.start h.toSite) (by rw [addr11 h.toWork]; exact slotRead h.toWork 11)
  obtain ⟨b,pb,gb⟩ := at27c0 pa
  have hb := (beginFlow h.toProtectedGuarded).step pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
    (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,pc,gc⟩ := at27c3 pb (hb.saved.live.read (.inl (.inl (by decide))))
  have hc := (beginFlow h.toProtectedGuarded).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,pd,gd⟩ := at27ca pc (by rw [addr10 hc.toWork]; exact slotRead hc.toWork 10)
  obtain ⟨e,pe,ge⟩ := at27ce pd
  obtain ⟨f,pf,gf,ff⟩ := at27d2 pe
  obtain ⟨u,pu,gu⟩ := at27d5 pf
  have len := cells.record
  have index := cells.index
  unfold Cell at len index
  have ix : gpr e 2 = word (i+1) := by rw [ge,gd,gc,gb,ga,addr11 h.toWork,index]; exact successor _
  have bound := h.batch.pending.small
  have count : (gpr e 0).toNat = items.length := by
    rw [ge,gd,gc,pb.mem]
    change ((memLoad t.external batchPtr 8).setWidth 64).toNat = _
    rw [h.batch.pending.count]
    change ((BitVec.ofNat 8 items.length).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]; omega
  rw [ff,ix,natWord (by omega),count] at pu
  simp only [decide_eq_true_eq] at pu
  have hu := (beginFlow h.toProtectedGuarded).step pu
    (by rw [gu,gf,ge,gd,gc,gb,ga]; rfl) (by rw [gu,gf,ge,gd,gc,gb,ga]; rfl)
    (by rw [gu,gf,ge,gd,gc,gb,ga]; rfl) (by rw [gu,gf,ge,gd,gc,gb,ga]; rfl)
  refine ⟨u,h.pass hu.block (by rw [gu,gf,ge,gd,gc,gb,ga]; rfl)
      (by rw [gu,gf,ge,gd,gc,gb,ga]; rfl) (by rw [gu,gf,ge,gd,gc,gb,ga]; rfl),
      ?_,by rw [gu,gf,ix],hu.cell cells.base⟩
  rw [gu,gf,ge,gd,addr10 hc.toWork,pc.mem,len]; exact nextRecord _

variable [StackModel σ] [Separate σ]

theorem Loop.run [Helpers] (h : Loop s t 0x2462 state items proj body xs)
    (ptr : gpr t 1 = actionPtr i + 12) (idx : gpr t 2 = word i)
    (base : Cell s t.external 12 Routine.send.input)
    (todo : List Item) (left : items.drop i = todo) (lt : i < items.length) :
    ProtectedReturns .send s (remaining state proj body todo xs) := by
  induction todo generalizing t i proj body xs with
  | nil =>
    have := congrArg List.length left
    rw [List.length_drop,List.length_nil] at this; omega
  | cons it todo ih =>
    have item : items[i] = it := by
      have first : (items.drop i)[0]? = some it := by rw [left]; rfl
      simpa [List.getElem?_drop,lt] using first
    have action := h.batch.pending.records i lt
    rw [item] at action
    rcases h.item action ptr idx base todo with fail | ⟨a,r,tail,ok,ha,cells⟩
    · exact fail
    rw [nextRemaining ok]
    obtain ⟨u,hu,next,inc,keep⟩ := ha.jump cells lt
    have drop : items.drop (i+1) = todo := by rw [← List.drop_drop,left]; rfl
    by_cases more : i+1 < items.length
    · rw [ite_eq_left more] at hu
      exact ih hu next inc keep drop more
    rw [ite_eq_right more] at hu
    have last := congrArg List.length drop
    rw [List.length_drop] at last
    have empty : todo = [] := List.length_eq_zero_iff.mp (by omega)
    rw [empty]
    obtain ⟨b,pb,gb⟩ := at27db (PrivateCursor.start hu.toSite)
    have hb := hu.pass ((beginFlow hu.toProtectedGuarded).sameRegs pb gb).block
      (by rw [gb]) (by rw [gb]) (by rw [gb])
    exact hb.finish h.args.ro

theorem Loop.begin [Helpers] (h : Loop s t 0x2455 state items proj body xs) (ne : items ≠ []) :
    ProtectedReturns .send s (remaining state proj body items xs) := by
  obtain ⟨a,pa,ga⟩ := at2455 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at245c pa
  have hb := (beginFlow h.toProtectedGuarded).step pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
    (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨u,w⟩ := at245e hb.toSite (by rw [addr12 hb.toWork]; exact slotWrite hb.toWork 12)
  have buf : gpr b 12 = Routine.send.input := by rw [gb,ga]; exact h.base
  rw [addr12 hb.toWork,buf] at w
  obtain ⟨hu,v⟩ := putCell hb.toProtectedGuarded 12 w
  have loop := h.pass (hb.block.chain hu) (by rw [w.regs,gb,ga]; rfl)
    (by rw [w.regs,gb,ga]; rfl) (by rw [w.regs,gb,ga]; rfl)
  exact loop.run (i := 0) (by rw [w.regs,gb,ga]; rfl) (by rw [w.regs,gb,BitVec.xor_self]; rfl)
    v items (List.drop_zero) (List.length_pos_iff.mpr ne)

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
