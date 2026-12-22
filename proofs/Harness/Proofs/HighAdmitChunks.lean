import Harness.Proofs.HighAdmitParser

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
variable {edits extra : List Nat} {p : Word} {d : Nat}

structure Block (s t u : X86.State σ) (pc : Nat) (edits : List Nat) : Prop
    extends ProtectedGuarded .send code s u pc where
  stackOnly : Delta t.external u.external (Below s 320)
  cells : ∀ i, Slot i → i ∉ edits → memLoad u.external (slotSP s i) 64 = memLoad t.external (slotSP s i) 64
  rbx : gpr u 3 = gpr t 3
  r14 : gpr u 14 = gpr t 14

theorem Block.cell (h : Block s t u pc edits) (v : Cell s t.external i x)
    (valid : Slot i := by decide) (free : i ∉ edits := by decide) : Cell s u.external i x :=
  (h.cells i valid free).trans v

theorem Block.chain (h : Block s t u pc edits) (r : Block s u a j extra) :
    Block s t a j (edits ++ extra) :=
  ⟨r.toProtectedGuarded,h.stackOnly.trans r.stackOnly,fun i hi ok =>
    (r.cells i hi (fun e => ok (List.mem_append_right _ e))).trans
      (h.cells i hi (fun e => ok (List.mem_append_left _ e))),
    r.rbx.trans h.rbx,r.r14.trans h.r14⟩

theorem Flow.block (h : Flow s t u pc) : Block s t u pc [] := by
  refine ⟨h.toProtectedGuarded,h.writes.widen (fun _ v => v.1),?_,h.rbx,h.r14⟩
  intro i valid _
  have pos := slotPos h.toWork i valid
  have depth : Space s 320 := h.space
  unfold Space at depth
  unfold Slot at valid
  exact h.writes.load _ _ (by omega) (by unfold Scratch; intros; omega)

theorem Flow.cell (h : Flow s t u pc) (v : Cell s t.external i x)
    (valid : Slot i := by decide) : Cell s u.external i x :=
  h.block.cell v valid (by simp)

theorem Block.afterFlow (h : Block s t u pc edits) (f : Flow s u a j) :
    Block s t a j edits := by simpa only [List.append_nil] using h.chain f.block

theorem Block.source (h : Block s t u pc edits) (src : Static t.external x xs) :
    Static u.external x xs := src.below h.stackOnly h.space

theorem putCell [Separate σ] (h : ProtectedGuarded .send code s t pc) (i : Nat)
    (w : CertPut t u j (slotSP s i) x) (valid : Slot i := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    Block s t u j [i] ∧ Cell s u.external i x := by
  have own := slotOK h.toWork i valid
  obtain ⟨hu,d,v⟩ := h.localStore (dest := away) w own
  refine ⟨⟨hu,h.slotBelow own d,?_,by rw [w.regs],by rw [w.regs]⟩,v⟩
  intro k hk ne
  have p := slotPos h.toWork i valid
  have q := slotPos h.toWork k hk
  have depth : Space s 320 := h.space
  have diff : k ≠ i := by simpa using ne
  unfold Space at depth
  unfold Slot at valid hk
  exact d.load _ _ (by omega) (by unfold Span; intros; omega)

theorem Block.identity (h : Block s t u pc edits) (old : Identity t.external i bs) :
    Identity u.external i bs := by
  have depth : Space s 320 := h.space
  have pos := idAddr i old.index
  have := old.index
  unfold Space at depth
  exact old.move h.stackOnly (by unfold Free Below; intros; omega)

theorem Block.action {item : Item} (h : Block s t u pc edits) (old : Action t.external i item) :
    Action u.external i item := by
  have depth : Space s 320 := h.space
  have pos := actionAddr i old.index
  have := old.index
  unfold Space at depth
  apply old.move h.stackOnly <;> unfold Free Below <;> intros <;> omega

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

theorem Block.chunk {slots : List Nat} (h : Block s t u pc slots) (q : Chunk t.external x xs) :
    Chunk u.external x xs := ⟨q.query,(h.source q.static).data⟩

theorem Flow.chunk (h : Flow s t u pc) (q : Chunk t.external x xs) :
    Chunk u.external x xs := h.block.chunk q

variable [Separate σ]

theorem advance24ae (h : ProtectedGuarded .send code s t 0x24ae)
    (src : Chunk t.external x (xs ++ ys)) (width : xs.length = 78)
    (ptr : gpr t 13 = x) (rem : dword t 15 = word32 (xs ++ ys).length) :
    ∃ u, Flow s t u 0x24be ∧ View u.external (cur s) (bump x xs.length) ys ∧
      gpr u 13 = bump x xs.length ∧ dword u 15 = word32 ys.length ∧ gpr u 12 = gpr t 12 := by
  obtain ⟨a,pa,ga⟩ := at24ae (PrivateCursor.start h.toSite)
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have p : gpr a 13 = bump x xs.length := by rw [ga,ptr,width]; rfl
  obtain ⟨b,w⟩ := at24b2 ha.toSite (by rw [curAddr ha.toWork]; exact writeCur ha.toWork)
  rw [curAddr ha.toWork,p] at w
  obtain ⟨hb,v⟩ := ha.putPtr w
  obtain ⟨c,pc,gc⟩ := at24b6 (PrivateCursor.start hb.toSite)
  have hc := hb.step pc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  have len : dword c 15 = word32 ys.length := by
    have size : dword b 15 = word32 (xs ++ ys).length := by rw [dword,w.regs,ga]; exact rem
    rw [dword,gc,size,List.length_append,width]
    exact (low32 _).trans (dropLen 78 ys.length)
  obtain ⟨u,z⟩ := at24ba hc.toSite (by rw [remAddr hc.toWork]; exact writeRem hc.toWork)
  rw [remAddr hc.toWork,len] at z
  obtain ⟨hu,here,sz⟩ := hc.putLen z (pc.mem.symm ▸ v)
  exact ⟨u,hu,(hu.chunk src.rest).view hu.toWork here sz,
    by rw [z.regs,gc,w.regs]; exact p,by rw [dword,z.regs]; exact len,
    by rw [z.regs,gc,w.regs,ga]; rfl⟩

theorem advance250f (h : ProtectedGuarded .send code s t 0x250f)
    (src : Chunk t.external x (xs ++ ys)) (width : xs.length = 3)
    (ptr : gpr t 13 = x) (rem : dword t 15 = word32 (xs ++ ys).length) :
    ∃ u, Flow s t u 0x251f ∧ View u.external (cur s) (bump x xs.length) ys ∧
      gpr u 13 = bump x xs.length ∧ dword u 15 = word32 ys.length ∧ gpr u 12 = gpr t 12 := by
  obtain ⟨a,pa,ga⟩ := at250f (PrivateCursor.start h.toSite)
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have p : gpr a 13 = bump x xs.length := by rw [ga,ptr,width]; rfl
  obtain ⟨b,w⟩ := at2513 ha.toSite (by rw [curAddr ha.toWork]; exact writeCur ha.toWork)
  rw [curAddr ha.toWork,p] at w
  obtain ⟨hb,v⟩ := ha.putPtr w
  obtain ⟨c,pc,gc⟩ := at2517 (PrivateCursor.start hb.toSite)
  have hc := hb.step pc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  have len : dword c 15 = word32 ys.length := by
    have size : dword b 15 = word32 (xs ++ ys).length := by rw [dword,w.regs,ga]; exact rem
    rw [dword,gc,size,List.length_append,width]
    exact (low32 _).trans (dropLen 3 ys.length)
  obtain ⟨u,z⟩ := at251b hc.toSite (by rw [remAddr hc.toWork]; exact writeRem hc.toWork)
  rw [remAddr hc.toWork,len] at z
  obtain ⟨hu,here,sz⟩ := hc.putLen z (pc.mem.symm ▸ v)
  exact ⟨u,hu,(hu.chunk src.rest).view hu.toWork here sz,
    by rw [z.regs,gc,w.regs]; exact p,by rw [dword,z.regs]; exact len,
    by rw [z.regs,gc,w.regs,ga]; rfl⟩

theorem advance2572 (h : ProtectedGuarded .send code s t 0x2572)
    (src : Chunk t.external x (xs ++ ys)) (width : xs.length = 35)
    (ptr : gpr t 13 = x) (rem : dword t 15 = word32 (xs ++ ys).length) :
    ∃ u, Flow s t u 0x2582 ∧ View u.external (cur s) (bump x xs.length) ys ∧
      gpr u 13 = bump x xs.length ∧ dword u 15 = word32 ys.length ∧ gpr u 0 = gpr t 0 ∧ gpr u 1 = gpr t 1 ∧ gpr u 2 = gpr t 2 ∧ gpr u 12 = gpr t 12 := by
  obtain ⟨a,pa,ga⟩ := at2572 (PrivateCursor.start h.toSite)
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have p : gpr a 13 = bump x xs.length := by rw [ga,ptr,width]; rfl
  obtain ⟨b,w⟩ := at2576 ha.toSite (by rw [curAddr ha.toWork]; exact writeCur ha.toWork)
  rw [curAddr ha.toWork,p] at w
  obtain ⟨hb,v⟩ := ha.putPtr w
  obtain ⟨c,pc,gc⟩ := at257a (PrivateCursor.start hb.toSite)
  have hc := hb.step pc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  have len : dword c 15 = word32 ys.length := by
    have size : dword b 15 = word32 (xs ++ ys).length := by rw [dword,w.regs,ga]; exact rem
    rw [dword,gc,size,List.length_append,width]
    exact (low32 _).trans (dropLen 35 ys.length)
  obtain ⟨u,z⟩ := at257e hc.toSite (by rw [remAddr hc.toWork]; exact writeRem hc.toWork)
  rw [remAddr hc.toWork,len] at z
  obtain ⟨hu,here,sz⟩ := hc.putLen z (pc.mem.symm ▸ v)
  exact ⟨u,hu,(hu.chunk src.rest).view hu.toWork here sz,
    by rw [z.regs,gc,w.regs]; exact p,by rw [dword,z.regs]; exact len,
    by rw [z.regs,gc,w.regs,ga]; rfl,
    by rw [z.regs,gc,w.regs,ga]; rfl,
    by rw [z.regs,gc,w.regs,ga]; rfl,
    by rw [z.regs,gc,w.regs,ga]; rfl⟩

theorem advance263a (h : ProtectedGuarded .send code s t 0x263a)
    (src : Chunk t.external x (xs ++ ys)) (width : xs.length = 14)
    (ptr : gpr t 13 = x) (rem : dword t 12 = word32 (xs ++ ys).length) :
    ∃ u, Flow s t u 0x264a ∧ View u.external (cur s) (bump x xs.length) ys ∧
      gpr u 13 = bump x xs.length ∧ dword u 12 = word32 ys.length := by
  obtain ⟨a,pa,ga⟩ := at263a (PrivateCursor.start h.toSite)
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have p : gpr a 13 = bump x xs.length := by rw [ga,ptr,width]; rfl
  obtain ⟨b,w⟩ := at263e ha.toSite (by rw [curAddr ha.toWork]; exact writeCur ha.toWork)
  rw [curAddr ha.toWork,p] at w
  obtain ⟨hb,v⟩ := ha.putPtr w
  obtain ⟨c,pc,gc⟩ := at2642 (PrivateCursor.start hb.toSite)
  have hc := hb.step pc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  have len : dword c 12 = word32 ys.length := by
    have size : dword b 12 = word32 (xs ++ ys).length := by rw [dword,w.regs,ga]; exact rem
    rw [dword,gc,size,List.length_append,width]
    exact (low32 _).trans (dropLen 14 ys.length)
  obtain ⟨u,z⟩ := at2646 hc.toSite (by rw [remAddr hc.toWork]; exact writeRem hc.toWork)
  rw [remAddr hc.toWork,len] at z
  obtain ⟨hu,here,sz⟩ := hc.putLen z (pc.mem.symm ▸ v)
  exact ⟨u,hu,(hu.chunk src.rest).view hu.toWork here sz,
    by rw [z.regs,gc,w.regs]; exact p,by rw [dword,z.regs]; exact len⟩

theorem advance26be (h : ProtectedGuarded .send code s t 0x26be)
    (src : Chunk t.external x (xs ++ ys)) (width : xs.length = 43)
    (ptr : gpr t 12 = x) (rem : dword t 15 = word32 (xs ++ ys).length) :
    ∃ u, Flow s t u 0x26ce ∧ View u.external (cur s) (bump x xs.length) ys ∧
      gpr u 12 = bump x xs.length ∧ dword u 15 = word32 ys.length := by
  obtain ⟨a,pa,ga⟩ := at26be (PrivateCursor.start h.toSite)
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have p : gpr a 12 = bump x xs.length := by rw [ga,ptr,width]; rfl
  obtain ⟨b,w⟩ := at26c2 ha.toSite (by rw [curAddr ha.toWork]; exact writeCur ha.toWork)
  rw [curAddr ha.toWork,p] at w
  obtain ⟨hb,v⟩ := ha.putPtr w
  obtain ⟨c,pc,gc⟩ := at26c6 (PrivateCursor.start hb.toSite)
  have hc := hb.step pc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  have len : dword c 15 = word32 ys.length := by
    have size : dword b 15 = word32 (xs ++ ys).length := by rw [dword,w.regs,ga]; exact rem
    rw [dword,gc,size,List.length_append,width]
    exact (low32 _).trans (dropLen 43 ys.length)
  obtain ⟨u,z⟩ := at26ca hc.toSite (by rw [remAddr hc.toWork]; exact writeRem hc.toWork)
  rw [remAddr hc.toWork,len] at z
  obtain ⟨hu,here,sz⟩ := hc.putLen z (pc.mem.symm ▸ v)
  exact ⟨u,hu,(hu.chunk src.rest).view hu.toWork here sz,
    by rw [z.regs,gc,w.regs]; exact p,by rw [dword,z.regs]; exact len⟩

theorem advance2718 (h : ProtectedGuarded .send code s t 0x2718)
    (src : Chunk t.external x (xs ++ ys)) (width : xs.length = 10)
    (ptr : gpr t 12 = x) (rem : dword t 15 = word32 (xs ++ ys).length) :
    ∃ u, Flow s t u 0x2728 ∧ View u.external (cur s) (bump x xs.length) ys ∧
      gpr u 12 = bump x xs.length ∧ dword u 15 = word32 ys.length := by
  obtain ⟨a,pa,ga⟩ := at2718 (PrivateCursor.start h.toSite)
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have p : gpr a 12 = bump x xs.length := by rw [ga,ptr,width]; rfl
  obtain ⟨b,w⟩ := at271c ha.toSite (by rw [curAddr ha.toWork]; exact writeCur ha.toWork)
  rw [curAddr ha.toWork,p] at w
  obtain ⟨hb,v⟩ := ha.putPtr w
  obtain ⟨c,pc,gc⟩ := at2720 (PrivateCursor.start hb.toSite)
  have hc := hb.step pc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  have len : dword c 15 = word32 ys.length := by
    have size : dword b 15 = word32 (xs ++ ys).length := by rw [dword,w.regs,ga]; exact rem
    rw [dword,gc,size,List.length_append,width]
    exact (low32 _).trans (dropLen 10 ys.length)
  obtain ⟨u,z⟩ := at2724 hc.toSite (by rw [remAddr hc.toWork]; exact writeRem hc.toWork)
  rw [remAddr hc.toWork,len] at z
  obtain ⟨hu,here,sz⟩ := hc.putLen z (pc.mem.symm ▸ v)
  exact ⟨u,hu,(hu.chunk src.rest).view hu.toWork here sz,
    by rw [z.regs,gc,w.regs]; exact p,by rw [dword,z.regs]; exact len⟩

theorem advance2770 (h : ProtectedGuarded .send code s t 0x2770)
    (src : Chunk t.external x (xs ++ ys)) (width : xs.length = 1)
    (ptr : gpr t 13 = x) (rem : dword t 15 = word32 (xs ++ ys).length) :
    ∃ u, Flow s t u 0x277e ∧ View u.external (cur s) (bump x xs.length) ys ∧
      gpr u 13 = bump x xs.length ∧ dword u 15 = word32 ys.length := by
  obtain ⟨a,pa,ga⟩ := at2770 (PrivateCursor.start h.toSite)
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have p : gpr a 13 = bump x xs.length := by rw [ga,ptr,width]; rfl
  obtain ⟨b,w⟩ := at2773 ha.toSite (by rw [curAddr ha.toWork]; exact writeCur ha.toWork)
  rw [curAddr ha.toWork,p] at w
  obtain ⟨hb,v⟩ := ha.putPtr w
  obtain ⟨c,pc,gc⟩ := at2777 (PrivateCursor.start hb.toSite)
  have hc := hb.step pc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  have len : dword c 15 = word32 ys.length := by
    have size : dword b 15 = word32 (xs ++ ys).length := by rw [dword,w.regs,ga]; exact rem
    rw [dword,gc,size,List.length_append,width,BitVec.sub_eq_add_neg]
    exact (low32 _).trans (dropLen 1 ys.length)
  obtain ⟨u,z⟩ := at277a hc.toSite (by rw [remAddr hc.toWork]; exact writeRem hc.toWork)
  rw [remAddr hc.toWork,len] at z
  obtain ⟨hu,here,sz⟩ := hc.putLen z (pc.mem.symm ▸ v)
  exact ⟨u,hu,(hu.chunk src.rest).view hu.toWork here sz,
    by rw [z.regs,gc,w.regs]; exact p,by rw [dword,z.regs]; exact len⟩

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
