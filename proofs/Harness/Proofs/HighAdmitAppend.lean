import Harness.Proofs.HighAdmitPayload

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
open JobChannel.Controller (natWord)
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
variable {items : List Item} {slots : List Nat}

theorem Block.batch (h : Block s t u pc slots) (b : Batch t.external state items body) :
    Batch u.external state items body := by
  have d := h.stackOnly
  have depth : Space s 320 := h.space
  have lim := b.hist.small
  unfold Space at depth
  exact ⟨b.seen.move d (by unfold Free Below; intros; omega),
    b.pending.move d (by unfold Free Below; intros; omega) (by unfold Free Below; intros; omega),
    b.hist.move d (by unfold Free Below; intros; omega)⟩

theorem Block.locals (h : Block s t u pc slots) (a : Locals s t.external i)
    (ten : 10 ∉ slots := by decide) (eleven : 11 ∉ slots := by decide) (twelve : 12 ∉ slots := by decide) :
    Locals s u.external i :=
  ⟨h.cell a.record (by decide) ten,h.cell a.index (by decide) eleven,h.cell a.base (by decide) twelve⟩

theorem updateUsed [Separate σ] (h : ProtectedGuarded .send code s t 0x27b1)
    (old : memLoad t.external 0x100466730 32 = word32 body.length)
    (data : Resident t.external providerPtr (body ++ xs))
    (fit : body.length + xs.length ≤ 0x400000) (len : gpr t 12 = word xs.length) :
    ∃ u, ProtectedGuarded .send code s u 0x27b8 ∧ Delta t.external u.external (Writing s) ∧
      HistoryBytes u.external (body ++ xs) ∧ gpr u = gpr t := by
  have ok : Writable 0x100466730 4 := .inl (by decide)
  obtain ⟨u,w⟩ := at27b1 h.toSite h.saved.live ok
  obtain ⟨hu,d,v⟩ := h.store w ok
    (by intro j l; right; change 0x100466730 ≤ j ∧ j < 0x100466734 at l
        change 0x100166694 ≤ j ∧ j < 0x1008a7744; omega) (by decide)
  have dv : Delta t.external u.external (fun j => 0x100466730 ≤ j ∧ j < 0x100466734) := d
  have pos : providerPtr.toNat = 0x100466740 := rfl
  refine ⟨u,hu,dv.widen (by intro j l; right; omega),
    ⟨?_,by rw [List.length_append]; exact fit,
      dv.bytes data (by rw [List.length_append]; omega) (by intros; omega)⟩,w.regs⟩
  rw [v (by decide) (by decide),old,dword,len,shrink,List.length_append]
  exact (BitVec.ofNat_add ..).symm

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
variable {items : List Item}

theorem appendSize (h : ProtectedGuarded .send code s t 0x277e) (b : Batch t.external state items body)
    (start : Cell s t.external 9 x) (src : Chunk t.external x xs)
    (finish : gpr t 13 = bump x xs.length) :
    ∃ u, Flow s t u (if body.length + xs.length ≤ 0x400000 then 0x27a2 else 0x2877) ∧
      gpr u 6 = x ∧ gpr u 7 = word body.length ∧ gpr u 2 = word xs.length ∧
      gpr u 12 = word xs.length ∧ gpr u 13 = gpr t 13 ∧ gpr u 15 = gpr t 15 ∧
      u.external = t.external := by
  obtain ⟨a,pa,ga⟩ := at277e (PrivateCursor.start h.toSite)
  have ha := (beginFlow h).step pa (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨c,pc,gc⟩ := at2781 pa (by rw [addr9 ha.toWork]; exact slotRead ha.toWork 9)
  obtain ⟨d,pd,gd⟩ := at2785 pc
  obtain ⟨e,pe,ge⟩ := at2788 pd
  have he := (beginFlow h).step pe (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
  unfold Cell at start
  have source : gpr c 6 = x := by rw [gc,addr9 ha.toWork,pa.mem,start]; rfl
  have target : gpr c 12 = bump x xs.length := by rw [gc,ga]; exact finish
  have size : gpr d 12 = word xs.length := by
    rw [gd,source,target]
    change x + word xs.length - x = _
    rw [BitVec.add_comm,BitVec.add_sub_cancel]
  have n : dword d 12 = word32 xs.length := by rw [dword,size,shrink]
  have lim := b.hist.small
  obtain ⟨f,pf,gf⟩ := at278b pe (he.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨g,pg,gg⟩ := at2791 pf
  obtain ⟨i,pi,gi⟩ := at2796 pg
  obtain ⟨j,pj,gj,fj⟩ := at2799 pi
  obtain ⟨u,pu,gu⟩ := at279c pj
  have count : gpr g 7 = word body.length := by
    rw [gg,gf,pe.mem,b.hist.count,widen32 (by omega)]; rfl
  have room : (gpr i 0).toNat = 0x400000 - body.length := by
    rw [gi,count,gg]
    change ((0x400000 : Word) - word body.length).toNat = _
    rw [BitVec.toNat_sub_of_le (by change (word body.length).toNat ≤ 0x400000; rw [natWord (by omega)]; exact lim),natWord (by omega)]; rfl
  have length : gpr i 2 = word xs.length := by
    rw [gi,gg,gf,ge,n,widen32 src.small]; rfl
  have test : (if cond j 2 then 0x2877 else 0x27a2 : Nat) =
      (if body.length + xs.length ≤ 0x400000 then 0x27a2 else 0x2877) := by
    rw [fj,room,length,natWord (by have := src.small; omega)]
    simp only [decide_eq_true_eq]; split <;> split <;> omega
  rw [test] at pu
  have flow := (beginFlow h).step pu (by rw [gu,gj,gi,gg,gf,ge,gd,gc,ga]; rfl)
    (by rw [gu,gj,gi,gg,gf,ge,gd,gc,ga]; rfl)
    (by rw [gu,gj,gi,gg,gf,ge,gd,gc,ga]; rfl) (by rw [gu,gj,gi,gg,gf,ge,gd,gc,ga]; rfl)
  refine ⟨u,flow,?_,?_,?_,?_,?_,?_,pu.mem⟩
  · rw [gu,gj,gi,gg,gf,ge,gd]; exact source
  · rw [gu,gj,gi]; exact count
  · rw [gu,gj,length]
  · rw [gu,gj,gi,gg,gf,ge]; exact size
  · rw [gu,gj,gi,gg,gf,ge,gd,gc,ga]; rfl
  rw [gu,gj,gi,gg,gf,ge,gd,gc,ga]; rfl

variable [StackModel σ] [Separate σ]

theorem appendCopy (h : ProtectedGuarded .send code s t 0x27a2)
    (b : Batch t.external state items body) (local_ : Locals s t.external i)
    (src : Chunk t.external (gpr t 6) xs) (used : gpr t 7 = word body.length)
    (len : gpr t 2 = word xs.length) (saved : gpr t 12 = word xs.length)
    (fit : body.length + xs.length ≤ 0x400000) :
    ∃ u, ProtectedGuarded .send code s u 0x27bc ∧ Batch u.external state items (body ++ xs) ∧
      Locals s u.external i ∧ gpr u 12 = Routine.send.input ∧ gpr u 13 = gpr t 13 ∧
      gpr u 15 = gpr t 15 ∧ gpr u 3 = gpr t 3 ∧ gpr u 14 = gpr t 14 := by
  obtain ⟨a,pa,ga⟩ := at27a2 (PrivateCursor.start h.toSite)
  obtain ⟨c,pc,gc⟩ := at27a9 pa
  have hc := h.move pc (by rw [gc,ga]; rfl) (by rw [gc,ga]; rfl)
  have ptr : gpr c 7 = bump providerPtr body.length := by
    rw [gc,ga]
    change gpr t 7 + providerPtr = _
    rw [used,BitVec.add_comm]; rfl
  have pos : (gpr c 7).toNat = 0x100466740 + body.length := by
    rw [ptr]; exact addr _ _ (by change 0x100466740 + _ < _; omega)
  have from_ : gpr c 6 = gpr t 6 := by rw [gc,ga]; rfl
  obtain ⟨d,hd,call,data⟩ := hc.copy (at27ac hc.toSite)
    (xs := xs) (by rw [from_,pc.mem]; exact src.static) (by unfold Dest; omega)
    (by rw [from_]; right; have := src.query; omega) (by rw [gc,ga]; exact len)
  have delta := call.delta
  rw [ptr] at delta data
  obtain ⟨d₁,count,bytes⟩ := copied hc.toWork (pc.mem.symm ▸ b.hist) delta data fit
  obtain ⟨e,he,d₂,hist,regs⟩ := updateUsed hd count bytes fit
    (by rw [call.saved 12 (by decide),gc,ga]; exact saved)
  have ch : Delta t.external e.external (Writing s) := pc.mem ▸ d₁.trans d₂
  have cells := local_.move ch h.space
  obtain ⟨u,pu,gu⟩ := at27b8 (PrivateCursor.start he.toSite) (by rw [addr12 he.toWork]; exact slotRead he.toWork 12)
  have hu := he.move pu (by rw [gu]; rfl) (by rw [gu]; rfl)
  refine ⟨u,hu,pu.mem.symm ▸ b.move ch h.space hist,pu.mem.symm ▸ cells,?_,?_,?_,?_,?_⟩
  · rw [gu,addr12 he.toWork]; exact cells.base
  · rw [gu]; change gpr e 13 = _; rw [regs,call.saved 13 (by decide),gc,ga]; rfl
  · rw [gu]; change gpr e 15 = _; rw [regs,call.saved 15 (by decide),gc,ga]; rfl
  · rw [gu]; change gpr e 3 = _; rw [regs,call.saved 3 (by decide),gc,ga]; rfl
  rw [gu]; change gpr e 14 = _; rw [regs,call.saved 14 (by decide),gc,ga]; rfl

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
variable {it : Item}

theorem loadAction (h : ProtectedGuarded .send code s t 0x2462)
    (action : Action t.external i it) (ptr : gpr t 1 = actionPtr i + 12) :
    ∃ u p, Flow s t u 0x2476 ∧ u.external = t.external ∧ gpr u 0 = word (tag it) ∧
      gpr u 1 = gpr t 1 ∧ gpr u 2 = gpr t 2 ∧ gpr u 7 = p ∧ gpr u 12 = gpr t 12 ∧
      gpr u 13 = gpr t 13 ∧ gpr u 15 = gpr t 15 ∧
      Buffer t.external p (payload it) ∧ p.toNat + (payload it).length ≤ 0x1008a7744 ∧
      cond u 5 = !(word (tag it) == 7) := by
  have idx := action.index
  have pos := actionAddr i idx
  obtain ⟨n,count,bound,data⟩ := action.bytes
  have front : gpr t 1 + 0xfffffffffffffff4 = actionPtr i := by
    rw [ptr,BitVec.add_assoc]; exact wordZero _
  have offset : (actionPtr i + 8).toNat = (actionPtr i).toNat + 8 := addr _ 8 (by omega)
  obtain ⟨a,pa,ga⟩ := at2462 (PrivateCursor.start h.toSite)
    (by rw [front]; exact h.saved.live.read (.inl (.inl (by omega))))
  have next : gpr a 1 + 0xfffffffffffffffc = actionPtr i + 8 := by
    have same : gpr a 1 = gpr t 1 := by rw [ga]; rfl
    rw [same,ptr,BitVec.add_assoc]; rfl
  obtain ⟨b,pb,gb⟩ := at2465 pa (by rw [next]; exact (pa.mem.symm ▸ h.saved.live : Layout a.external).read (.inl (.inl (by omega))))
  obtain ⟨c,pc,gc⟩ := at2468 pb
  obtain ⟨d,pd,gd⟩ := at246f pc
  obtain ⟨u,pu,gu,fu⟩ := at2472 pd
  have hu := (beginFlow h).step pu (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl)
    (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl)
  have tagEq : gpr d 0 = word (tag it) := by
    rw [gd,gc,gb,ga,front,action.kind,widen32 (tagSmall it)]; rfl
  have p : (bump batchPtr n).toNat = 0x1003666b0 + n :=
    addr _ _ (by change 0x1003666b0 + n < _; omega)
  refine ⟨u,bump batchPtr n,hu,pu.mem,by rw [gu,tagEq],?_,?_,?_,?_,?_,?_,
    ⟨.inl (.inl (by omega)),data⟩,by omega,?_⟩
  · rw [gu,gd,gc,gb,ga]; rfl
  · rw [gu,gd,gc,gb,ga]; rfl
  · rw [gu,gd,gc,gb,next,pa.mem,count,widen32 (by omega)]
    change word n + batchPtr = _
    rw [BitVec.add_comm]; rfl
  · rw [gu,gd,gc,gb,ga]; rfl
  · rw [gu,gd,gc,gb,ga]; rfl
  · rw [gu,gd,gc,gb,ga]; rfl
  rw [fu,tagEq]

theorem saveAction [Separate σ] (h : ProtectedGuarded .send code s t 0x2462)
    (action : Action t.external i it) (ptr : gpr t 1 = actionPtr i + 12)
    (idx : gpr t 2 = word i) (base : Cell s t.external 12 Routine.send.input) :
    ∃ u, Block s t u (itemPC it) [10,11,9] ∧ Locals s u.external i ∧
      Action u.external i it ∧ Stored s u.external i (payload it) ∧
      gpr u 0 = word (tag it) ∧ gpr u 1 = actionPtr i + 12 ∧
      gpr u 12 = gpr t 12 ∧ gpr u 13 = gpr t 13 ∧ gpr u 15 = gpr t 15 := by
  obtain ⟨a,p,ha,_,tagEq,r1,r2,r7,r12,r13,r15,buf,bound,flag⟩ := loadAction h action ptr
  have wa : DataWritable a (gpr a 5 + 0xffffffffffffffb8) 8 := by
    rw [addr10 ha.toWork]; exact slotWrite ha.toWork 10
  obtain ⟨b,w⟩ := at2476 ha.toSite wa
  have fb := flags2476 ha.toSite wa ha.saved.live w.next
  rw [addr10 ha.toWork,r1,ptr] at w
  obtain ⟨hb,record⟩ := putCell ha.toProtectedGuarded 10 w
  have wb : DataWritable b (gpr b 5 + 0xffffffffffffffb0) 8 := by
    rw [addr11 hb.toWork]; exact slotWrite hb.toWork 11
  obtain ⟨c,v⟩ := at247a hb.toSite wb
  have fc := flags247a hb.toSite wb hb.saved.live v.next
  rw [addr11 hb.toWork,w.regs,r2,idx] at v
  obtain ⟨hc,index⟩ := putCell hb.toProtectedGuarded 11 v
  have wc : DataWritable c (gpr c 5 + 0xffffffffffffffc0) 8 := by
    rw [addr9 hc.toWork]; exact slotWrite hc.toWork 9
  obtain ⟨d,z⟩ := at247e hc.toSite wc
  have fd := flags247e hc.toSite wc hc.saved.live z.next
  rw [addr9 hc.toWork,v.regs,w.regs,r7] at z
  obtain ⟨hd,data⟩ := putCell hc.toProtectedGuarded 9 z
  obtain ⟨u,pu,gu⟩ := at2482 (PrivateCursor.start hd.toSite)
  rw [fd,fc,fb,flag,selectPC] at pu
  have end_ := (beginFlow hd.toProtectedGuarded).sameRegs pu gu
  have right := hd.afterFlow end_
  have go := ((ha.block.chain hb).chain hc).chain right
  have storedPtr := (hc.chain right).cell record
  have obj := go.action action
  refine ⟨u,go,⟨storedPtr,right.cell index,go.cell base⟩,obj,
    ⟨p,action.index,storedPtr,end_.cell data,obj.size,?_,bound⟩,?_,?_,?_,?_,?_⟩
  · exact (go.source (show Static t.external p (payload it) from ⟨buf,by omega⟩)).toBuffer
  · rw [gu,z.regs,v.regs,w.regs,tagEq]
  · rw [gu,z.regs,v.regs,w.regs,r1,ptr]
  · rw [gu,z.regs,v.regs,w.regs,r12]
  · rw [gu,z.regs,v.regs,w.regs,r13]
  rw [gu,z.regs,v.regs,w.regs,r15]

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
