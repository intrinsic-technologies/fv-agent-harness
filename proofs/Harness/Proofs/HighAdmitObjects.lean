import Harness.Proofs.HighAdmitPayload
import Harness.Proofs.HighAdmitRecords
import Harness.Proofs.HighAdmitFirst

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

variable [StackModel σ] [Separate σ]

theorem message [Helpers] (h : ProtectedGuarded .send code s t 0x2488) (state : History.State)
    (ro : Constants s.external) (src : Chunk t.external x xs) (ptr : gpr t 13 = x)
    (len : dword t 15 = word32 xs.length) (store : Stored s t.external i body) :
    (eat xs (Record.message body).json = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (Record.message body).json = some tail ∧ Flow s t u 0x27bc ∧
      gpr u 12 = gpr t 12 ∧ gpr u 13 = bump x (Record.message body).json.length ∧
      dword u 15 = word32 tail.length := by
  change (eat xs (messageKey ++ quoted body ++ literal "}]}") = none ∧ _) ∨ _
  rcases test2488 h state ro src ptr len with ⟨no,fail⟩ | ⟨a,rest,yes,ha,addr,n,ba⟩
  · exact .inl ⟨badHead (badHead no _) _,fail⟩
  rw [eat_iff.mp yes] at n
  obtain ⟨b,hb,v,_,_,bb⟩ := advance24ae ha.toProtectedGuarded
    (ha.chunk (src.cast (eat_iff.mp yes))) rfl addr n
  rcases quote24be hb.toProtectedGuarded state ro v ((ha.join hb).block.payload store) with
    ⟨no,fail⟩ | ⟨c,more,q,hc,v',bc,zero⟩
  · exact .inl ⟨badHead (badRest yes no) _,fail⟩
  have seen := eatJoin yes q
  rcases messageClose hc.toProtectedGuarded state ro zero v' with ⟨no,fail⟩ | ⟨d,last,e,hd,bd,p,l⟩
  · exact .inl ⟨badRest seen no,fail⟩
  rw [eat_iff.mp e] at l
  obtain ⟨f,hf,_,pos,size,bf⟩ := advance250f hd.toProtectedGuarded
    (hd.chunk ((fromView v').cast (eat_iff.mp e))) rfl p l
  obtain ⟨u,pu,gu⟩ := at251f (PrivateCursor.start hf.toSite)
  have hu := ((((ha.join hb).join hc).join hd).join hf).sameRegs pu gu
  refine .inr ⟨u,last,eatJoin seen e,hu,?_,?_,?_⟩
  · rw [gu,bf,bd,bc,bb,ba]
  · change gpr u 13 = bump x (messageKey ++ quoted body ++ literal "}]}").length
    rw [gu,pos,List.length_append,List.length_append,bump_add,bump_add]
  rw [dword,gu]; exact size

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
variable {cmd : Call}

variable [Separate σ]

theorem selectTool (h : ProtectedGuarded .send code s t 0x252e) (tools : Tools s.external)
    (action : Action t.external i (.call cmd)) (entry : gpr t 1 = actionPtr i + 12)
    (index : gpr t 0 = word cmd.tool.tag.toNat) :
    ∃ u k, Block s t u 0x2541 [15] ∧ Identity u.external k cmd.id ∧
      Cell s u.external 15 (pcAt (nameOffset cmd.tool)) ∧ gpr u 12 = word k ∧
      gpr u 13 = gpr t 13 ∧ gpr u 15 = gpr t 15 := by
  have idx := action.index
  have pos := actionAddr i idx
  obtain ⟨k,name,rec⟩ := action.id cmd rfl
  have addrK : gpr t 1 + 0xfffffffffffffff8 = actionPtr i + 4 := by rw [entry,BitVec.add_assoc]; rfl
  have key : (actionPtr i + 4).toNat = (actionPtr i).toNat + 4 := addr _ 4 (by omega)
  obtain ⟨a,pa,ga⟩ := at252e (PrivateCursor.start h.toSite) (by
    rw [addrK]; exact h.saved.live.read (.inl (.inl (by omega))))
  obtain ⟨b,pb,gb⟩ := at2532 pa
  have hb := (beginFlow h).step pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
    (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have tab : gpr b 1 + (gpr b 0 <<< (3 : Nat)) + 0 = tablePtr cmd.tool := by
    have base : gpr b 1 = 0x10002e040 := by rw [gb]; rfl
    have eq : gpr b 0 = gpr t 0 := by rw [gb,ga]; rfl
    rw [base,eq,index]; exact tableIndex cmd.tool
  obtain ⟨c,pc,gc⟩ := at2539 pb (by
    rw [tab]; exact hb.saved.live.read (.inr (.inr (.inl (tableRange cmd.tool)))))
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have nm : gpr c 0 = pcAt (nameOffset cmd.tool) := by rw [gc,tab,hb.table tools cmd.tool]; rfl
  obtain ⟨u,w⟩ := at253d hc.toSite (by rw [addr15 hc.toWork]; exact slotWrite hc.toWork 15)
  rw [addr15 hc.toWork,nm] at w
  obtain ⟨hu,save⟩ := putCell hc.toProtectedGuarded 15 w
  have go := hc.block.chain hu
  refine ⟨u,k,go,go.identity rec,save,?_,?_,?_⟩
  · rw [w.regs,gc,gb,ga,addrK,name,widen32 (by have := rec.index; omega)]; rfl
  · rw [w.regs,gc,gb,ga]; rfl
  rw [w.regs,gc,gb,ga]; rfl

theorem callHeader [StackModel σ] (h : ProtectedGuarded .send code s t 0x2524)
    (state : History.State) (ro : Constants s.external) (tools : Tools s.external)
    (action : Action t.external i (.call cmd)) (entry : gpr t 1 = actionPtr i + 12)
    (index : gpr t 0 = word cmd.tool.tag.toNat)
    (src : Chunk t.external x xs) (ptr : gpr t 13 = x) (len : dword t 15 = word32 xs.length) :
    (eat xs callKey = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u k tail, eat xs callKey = some tail ∧ Block s t u 0x255d [15] ∧
      Identity u.external k cmd.id ∧ Cell s u.external 15 (pcAt (nameOffset cmd.tool)) ∧
      gpr u 12 = word k ∧ gpr u 13 = x ∧ dword u 15 = word32 xs.length := by
  obtain ⟨a,pa,ga,fa⟩ := at2524 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at2528 pa
  rw [fa,len,natWord32 src.small] at pb
  have hb := (beginFlow h).sameRegs pb (gb.trans ga)
  by_cases lt : xs.length < 35
  · simp only [lt,decide_true,ite_true] at hb
    exact .inl ⟨short lt,reject hb.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hb
  obtain ⟨c,k,hc,rec,save,r12,r13,r15⟩ := selectTool hb.toProtectedGuarded tools
    (hb.block.action action) (by rw [gb,ga,entry]) (by rw [gb,ga,index])
  obtain ⟨d,pd,gd⟩ := at2541 (PrivateCursor.start hc.toSite)
  obtain ⟨e,pe,ge⟩ := at2546 pd
  obtain ⟨f,pf,gf⟩ := at2549 pe
  have hf := (beginFlow hc.toProtectedGuarded).step pf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
    (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  have here : gpr f 7 = x := by rw [gf,ge,gd]; change gpr c 13 = _; rw [r13,gb,ga]; exact ptr
  obtain ⟨g,_,call,ok⟩ := literalCall (pat := callKey) hf.toProtectedGuarded (at2550 hf.toSite) ro (xs := xs)
    (by rw [here]; exact (hf.chunk (hc.chunk (hb.chunk src))).static)
    recordImage.2.2.2.1 (by rw [gf]; rfl) (by exact Nat.le_of_not_gt lt) (by rw [gf,ge,gd]; rfl)
  have hg := hf.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at2555 (PrivateCursor.start hg.toSite)
  obtain ⟨u,pu,gu⟩ := at2557 pj
  rw [fj,ok] at pu
  have hu := hg.sameRegs pu (gu.trans gj)
  by_cases eq : xs.take callKey.length = callKey
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,k,_,eatSome eq,(hb.block.chain hc).afterFlow hu,hu.block.identity rec,
    hu.cell save,?_,?_,?_⟩
  · rw [gu,gj,call.saved 12 (by decide),gf,ge,gd]; exact r12
  · rw [gu,gj,call.saved 13 (by decide),gf,ge,gd]; change gpr c 13 = _; rw [r13,gb,ga]; exact ptr
  rw [dword,gu,gj,call.saved 15 (by decide),gf,ge,gd]; change (gpr c 15).setWidth 32 = _; rw [r15,gb,ga]; exact len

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
variable {id : Bytes}

variable [Separate σ]

theorem selectId (h : ProtectedGuarded .send code s t 0x255d)
    (src : Chunk t.external x (callKey ++ xs))
    (idx : gpr t 12 = word k) (ptr : gpr t 13 = x)
    (len : dword t 15 = word32 (callKey ++ xs).length) :
    ∃ u, Block s t u 0x2590 [14] ∧ View u.external (cur s) (bump x callKey.length) xs ∧
      Cell s u.external 14 (idPtr k) ∧ gpr u 2 = idPtr k ∧ gpr u 15 = idPtr k + 1 := by
  obtain ⟨a,pa,ga⟩ := at255d (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at2560 pa
  obtain ⟨c,pc,gc⟩ := at2564 pb
  obtain ⟨d,pd,gd⟩ := at256b pc
  obtain ⟨e,pe,ge⟩ := at256f pd
  have he := (beginFlow h).step pe (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
    (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  have q : gpr e 0 = word k <<< (6 : Nat) := by
    rw [ge,gd,gc,gb,ga]; change gpr t 12 <<< (6 : Nat) = _; rw [idx]
  have pos : gpr e 2 = idPtr k := by
    rw [ge,gd,gc,gb,ga]
    change (0x100866740 : Word) + (gpr t 12 <<< (0 : Nat)) + 0 + (gpr t 12 <<< (6 : Nat)) = _
    rw [idx,BitVec.shiftLeft_zero,wordZero,BitVec.add_assoc,idScale]; rfl
  obtain ⟨f,hf,v,_,_,r0,r1,r2,r12⟩ := advance2572 he.toProtectedGuarded (he.chunk src) rfl
    (by rw [ge,gd,gc,gb,ga]; exact ptr) (by rw [dword,ge,gd,gc,gb,ga]; exact len)
  have base : gpr f 1 = 0x100866740 := by rw [r1,ge,gd,gc]; rfl
  have index : gpr f 12 = word k := by rw [r12,ge,gd,gc,gb,ga]; exact idx
  obtain ⟨g,pg,gg⟩ := at2582 (PrivateCursor.start hf.toSite)
  obtain ⟨j,pj,gj⟩ := at2585 pg
  obtain ⟨l,pl,gl⟩ := at2589 pj
  have hl := hf.step pl (by rw [gl,gj,gg]; rfl) (by rw [gl,gj,gg]; rfl)
    (by rw [gl,gj,gg]; rfl) (by rw [gl,gj,gg]; rfl)
  have start : gpr l 2 = idPtr k := by rw [gl,gj,gg]; exact r2.trans pos
  have byte : gpr l 15 = idPtr k + 1 := by
    rw [gl,gj,gg]
    change gpr f 1 + ((gpr f 0 + gpr f 12) <<< (0 : Nat)) + 0 + 1 = _
    rw [base,r0,q,index,BitVec.shiftLeft_zero,wordZero,BitVec.add_comm (word k <<< (6 : Nat)),idScale]
    rfl
  obtain ⟨u,w⟩ := at258c hl.toSite (by rw [addr14 hl.toWork]; exact slotWrite hl.toWork 14)
  rw [addr14 hl.toWork,start] at w
  obtain ⟨hu,eq⟩ := putCell hl.toProtectedGuarded 14 w
  exact ⟨u,(he.join hl).block.chain hu,viewAfterCell hl.toWork w.toPutBlock (pl.mem.symm ▸ v),
    eq,by rw [w.regs,start],by rw [w.regs,byte]⟩

theorem quoteId [Helpers] [StackModel σ] (h : ProtectedGuarded .send code s t 0x2590) (state : History.State)
    (ro : Constants s.external) (v : View t.external (cur s) x xs)
    (rec : Identity t.external i id) (size : gpr t 2 = idPtr i) (data : gpr t 15 = idPtr i + 1) :
    (eat xs (quoted id) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (quoted id) = some tail ∧ Flow s t u 0x25a7 ∧
      View u.external (cur s) (bump x (quoted id).length) tail ∧ gpr u 15 = idPtr i + 1 := by
  have pos := idAddr i rec.index
  have hi := rec.index
  have count := rec.size
  have bound : (idPtr i + 1).toNat + id.length ≤ 0x1008a7744 := by
    have : (idPtr i + 1).toNat = (idPtr i).toNat + 1 := addr _ 1 (by omega)
    omega
  obtain ⟨a,pa,ga⟩ := at2590 (PrivateCursor.start h.toSite)
    (by rw [size,wordZero]; exact h.saved.live.read (.inl (.inl (by omega))))
  obtain ⟨b,pb,gb⟩ := at2593 pa
  obtain ⟨c,pc,gc⟩ := at2597 pb
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have src : gpr c 6 = idPtr i + 1 := by rw [gc,gb,ga]; exact data
  have n : dword c 2 = word32 id.length := by
    rw [dword,gc,gb,ga,size,wordZero,rec.len]; exact idLen count
  obtain ⟨d,done⟩ := callQuote (raw := id) hc.toProtectedGuarded (at259a hc.toSite) ro (pc.mem.symm ▸ v)
    (by rw [gc,gb,ga]; exact curAddr h.toWork) (by rw [src,pc.mem]; exact rec.buffer)
    (by rw [src]; exact bound) n
  have hd := hc.parse done
  obtain ⟨e,pe,ge,fe⟩ := at259f (PrivateCursor.start hd.toSite)
  obtain ⟨u,pu,gu⟩ := at25a1 pe
  rw [fe,dword,done.result] at pu
  have hu := hd.sameRegs pu (gu.trans ge)
  cases eq : eat xs (quoted id) with
  | none =>
    rw [eq] at hu
    exact .inl ⟨rfl,reject hu.toProtectedGuarded⟩
  | some tail =>
    rw [eq] at hu
    refine .inr ⟨u,tail,rfl,hu,?_,?_⟩
    · rw [pu.mem]
      have rem := done.view
      rw [eq] at rem
      exact hd.tailView rem (eat_iff.mp eq) v
    rw [gu,ge,done.call.saved 15 (by decide),gc,gb,ga]; exact data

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
variable {tool : Tool}

variable [StackModel σ] [Separate σ]

theorem nameLength (h : ProtectedGuarded .send code s t 0x25d5) (ro : Constants s.external)
    (label : Cell s t.external 15 (pcAt (nameOffset tool)))
    (len : dword t 12 = word32 (nameKey ++ xs).length) :
    ∃ u, Block s t u 0x25e9 [13] ∧ Cell s u.external 13 (gpr t 15) ∧
      dword u 12 = word32 xs.length ∧ gpr u 13 = gpr t 13 ∧
      gpr u 15 = pcAt (nameOffset tool) ∧ gpr u 0 = word (literal tool.name).length := by
  obtain ⟨a,w⟩ := at25d5 h.toSite (by rw [addr13 h.toWork]; exact slotWrite h.toWork 13)
  rw [addr13 h.toWork] at w
  obtain ⟨ha,save⟩ := putCell h 13 w
  have slot := ha.cell label
  unfold Cell at slot
  obtain ⟨b,pb,gb⟩ := at25d9 (PrivateCursor.start ha.toSite)
  have hb := (beginFlow ha.toProtectedGuarded).step pb (by rw [gb]; rfl) (by rw [gb]; rfl)
    (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,pc,gc⟩ := at25dd pb (by rw [addr15 hb.toWork]; exact slotRead hb.toWork 15)
  obtain ⟨d,pd,gd⟩ := at25e1 pc
  have hd := (beginFlow ha.toProtectedGuarded).step pd (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
    (by rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  have source : gpr d 7 = pcAt (nameOffset tool) := by rw [gd,gc,addr15 hb.toWork,pb.mem,slot]; rfl
  obtain ⟨u,call,val⟩ := hd.toProtectedGuarded.strlen (at25e4 hd.toSite)
    (by rw [source]; exact (hd.constants ro).static (nameImage tool).1) (nameImage tool).2
  have hu := hd.libStep call
  refine ⟨u,ha.afterFlow hu,hu.cell save,?_,?_,?_,val⟩
  · have size : dword a 12 = word32 (nameKey ++ xs).length := by rw [dword,w.regs]; exact len
    rw [dword,call.saved 12 (by decide),gd,gc,gb,size,List.length_append]
    exact (low32 _).trans (dropLen 9 xs.length)
  · rw [call.saved 13 (by decide),gd,gc,gb,w.regs]; rfl
  rw [call.saved 15 (by decide),gd,gc,addr15 hb.toWork,pb.mem,slot]; rfl

theorem checkName (h : ProtectedGuarded .send code s t 0x25e9) (state : History.State)
    (ro : Constants s.external) (src : Chunk t.external (x+9) xs) (ptr : gpr t 13 = x)
    (len : dword t 12 = word32 xs.length)
    (label : gpr t 15 = pcAt (nameOffset tool)) (count : gpr t 0 = word (literal tool.name).length) :
    (eat xs (literal tool.name) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (literal tool.name) = some tail ∧ Flow s t u 0x2611 ∧
      gpr u 13 + gpr u 15 = bump (x+9) (literal tool.name).length ∧
      dword u 12 = word32 tail.length := by
  have n : dword t 0 = word32 (literal tool.name).length := by rw [dword,count,shrink]
  obtain ⟨a,pa,ga,fa⟩ := at25e9 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at25ec pa
  rw [fa,len,n,natWord32 src.small,natWord32 (smallName tool)] at pb
  have hb := (beginFlow h).step pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
    (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  by_cases lt : xs.length < (literal tool.name).length
  · simp only [lt,decide_true,ite_true] at hb
    exact .inl ⟨short lt,reject hb.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hb
  obtain ⟨c,pc,gc⟩ := at25f2 (PrivateCursor.start hb.toSite)
  obtain ⟨d,pd,gd⟩ := at25f6 pc
  obtain ⟨e,pe,ge⟩ := at25f8 pd
  obtain ⟨f,pf,gf⟩ := at25fb pe
  obtain ⟨g,pg,gg⟩ := at25fe pf
  obtain ⟨l,pl,gl⟩ := at2601 pg
  have hl := hb.step pl (by rw [gl,gg,gf,ge,gd,gc]; rfl) (by rw [gl,gg,gf,ge,gd,gc]; rfl)
    (by rw [gl,gg,gf,ge,gd,gc]; rfl) (by rw [gl,gg,gf,ge,gd,gc]; rfl)
  have p : gpr l 13 = x+9 := by
    rw [gl,gg,gf,ge,gd,gc,gb,ga]; change gpr t 13 + 9 = _; rw [ptr]
  have va : gpr l 7 = x+9 := by
    rw [gl,gg,gf,ge,gd,gc,gb,ga]; change gpr t 13 + 9 = _; rw [ptr]
  have vb : gpr l 6 = pcAt (nameOffset tool) := by rw [gl,gg,gf,ge,gd,gc,gb,ga]; exact label
  have vc : gpr l 2 = word (literal tool.name).length := by
    rw [gl,gg,gf,ge,gd]; change (dword c 0).setWidth 64 = _
    have cn : dword c 0 = dword t 0 := by rw [dword,gc,gb,ga]; rfl
    rw [cn,n,widen32 (smallName tool)]
  have backup : gpr l 15 = gpr l 2 := by rw [gl,gg]; rfl
  obtain ⟨i,_,call,ok⟩ := compare hl.toProtectedGuarded (at2604 hl.toSite)
    (by rw [va]; exact (hl.chunk src).static)
    (by rw [vb]; exact head ((hl.constants ro).static (nameImage tool).1)) (Nat.le_of_not_gt lt) vc
  have hi := hl.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at2609 (PrivateCursor.start hi.toSite)
  obtain ⟨u,pu,gu⟩ := at260b pj
  rw [fj,ok] at pu
  have hu := hi.sameRegs pu (gu.trans gj)
  by_cases eq : xs.take (literal tool.name).length = literal tool.name
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_⟩
  · rw [gu,gj,call.saved 13 (by decide),call.saved 15 (by decide),p,backup,vc]; rfl
  have size : dword u 12 = word32 xs.length - word32 (literal tool.name).length := by
    rw [dword,gu,gj,call.saved 12 (by decide),gl,gg,gf,ge,gd,gc,gb,ga,len,n]; exact low32 _
  have split := eat_iff.mp (eatSome eq)
  have sum := congrArg List.length split
  rw [List.length_append] at sum
  rw [size,sum,BitVec.sub_eq_add_neg,dropLen]

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
