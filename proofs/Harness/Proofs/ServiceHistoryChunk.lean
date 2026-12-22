import Harness.Proofs.ServiceHistoryCells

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

structure Chunk (m : σ) (x : Word) (xs : Bytes) : Prop where
  query : 0x100de7db0 ≤ x.toNat ∧ x.toNat + xs.length ≤ 0x100fe7db0
  data : Resident m x xs

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem fromView (v : View m y x xs) : Chunk m x xs := ⟨v.query,v.data⟩

theorem Chunk.static (q : Chunk m x xs) : Static m x xs :=
  ⟨⟨.inr (.inr (.inr (by have := q.query; omega))),q.data⟩,by have := q.query; omega⟩

theorem Chunk.small (q : Chunk m x xs) : xs.length < 2^32 := by have := q.query; omega

theorem Chunk.rest (q : Chunk m x (xs ++ ys)) : Chunk m (bump x xs.length) ys := by
  have := q.query
  rw [List.length_append] at this
  exact ⟨by rw [addr _ _ (by omega)]; omega,q.data.tail⟩

theorem Chunk.head (q : Chunk m x (xs ++ ys)) : Chunk m x xs := by
  have := q.query
  rw [List.length_append] at this
  exact ⟨by omega,q.data.head⟩

theorem Chunk.cast (q : Chunk m x xs) (eq : xs = ys) : Chunk m x ys := eq ▸ q

theorem Chunk.drop (q : Chunk m x xs) (eq : xs = bs ++ ys) :
    Chunk m (bump x bs.length) ys := (q.cast eq).rest

theorem combineEat (xs ys bs : Bytes) :
    eat xs (ys ++ bs) = (eat xs ys).bind (fun rest => eat rest bs) := by
  apply Option.ext
  intro zs
  rw [Option.bind_eq_some_iff,eat_iff,List.append_assoc]
  constructor
  · intro eq; exact ⟨_,eat_iff.mpr eq,eat_iff.mpr rfl⟩
  rintro ⟨rest,eq,last⟩
  rw [eat_iff.mp eq,eat_iff.mp last]

theorem eatJoin (a : eat xs ys = some tail) (b : eat tail bs = some proj) :
    eat xs (ys ++ bs) = some proj := by rw [combineEat,a]; exact b

end

theorem Chunk.view (q : Chunk t.external x xs) (h : Work .send code s t pc)
    (ptr : memLoad t.external (cur s) 64 = x)
    (len : memLoad t.external (cur s + 8) 32 = word32 xs.length) :
    View t.external (cur s) x xs := by
  have pos := curPos h
  have depth : Space s 320 := h.space
  unfold Space at depth
  exact ⟨by omega,q.query,ptr,len,q.data⟩

theorem Block.chunk {slots : List Nat} (h : Block s t u pc slots) (q : Chunk t.external x xs) :
    Chunk u.external x xs := ⟨q.query,(h.source q.static).data⟩

theorem Flow.chunk (h : Flow s t u pc) (q : Chunk t.external x xs) :
    Chunk u.external x xs := h.block.chunk q

variable [Separate σ]

theorem advance24ae (h : Guarded .send code s t 0x24ae)
    (src : Chunk t.external x (xs ++ ys)) (width : xs.length = 78)
    (ptr : gpr t 13 = x) (rem : dword t 15 = word32 (xs ++ ys).length) :
    ∃ u, Flow s t u 0x24be ∧ View u.external (cur s) (bump x xs.length) ys ∧
      gpr u 13 = bump x xs.length ∧ dword u 15 = word32 ys.length ∧ gpr u 12 = gpr t 12 := by
  obtain ⟨a,pa,ga⟩ := at24ae h.toSite.start
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have p : gpr a 13 = bump x xs.length := by rw [ga,ptr,width]; rfl
  obtain ⟨b,w⟩ := at24b2 ha.toSite (by rw [curAddr ha.toWork]; exact writeCur ha.toWork)
  rw [curAddr ha.toWork,p] at w
  obtain ⟨hb,v⟩ := ha.putPtr w
  obtain ⟨c,pc,gc⟩ := at24b6 hb.toSite.start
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

theorem advance250f (h : Guarded .send code s t 0x250f)
    (src : Chunk t.external x (xs ++ ys)) (width : xs.length = 3)
    (ptr : gpr t 13 = x) (rem : dword t 15 = word32 (xs ++ ys).length) :
    ∃ u, Flow s t u 0x251f ∧ View u.external (cur s) (bump x xs.length) ys ∧
      gpr u 13 = bump x xs.length ∧ dword u 15 = word32 ys.length ∧ gpr u 12 = gpr t 12 := by
  obtain ⟨a,pa,ga⟩ := at250f h.toSite.start
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  have p : gpr a 13 = bump x xs.length := by rw [ga,ptr,width]; rfl
  obtain ⟨b,w⟩ := at2513 ha.toSite (by rw [curAddr ha.toWork]; exact writeCur ha.toWork)
  rw [curAddr ha.toWork,p] at w
  obtain ⟨hb,v⟩ := ha.putPtr w
  obtain ⟨c,pc,gc⟩ := at2517 hb.toSite.start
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

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
