import Harness.Proofs.HighAdmitObjects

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
variable {cmd : Call} {id : Bytes} {tool : Tool}

variable [StackModel σ] [Separate σ]

theorem callIdField [Helpers] (h : ProtectedGuarded .send code s t 0x2524) (state : History.State)
    (ro : Constants s.external) (tools : Tools s.external) (action : Action t.external i (.call cmd))
    (entry : gpr t 1 = actionPtr i + 12) (index : gpr t 0 = word cmd.tool.tag.toNat)
    (src : Chunk t.external x xs) (ptr : gpr t 13 = x) (len : dword t 15 = word32 xs.length) :
    (eat xs (idField cmd.id) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u k tail, eat xs (idField cmd.id) = some tail ∧ Block s t u 0x25a7 [15,14] ∧
      View u.external (cur s) (bump x (idField cmd.id).length) tail ∧
      Identity u.external k cmd.id ∧ Cell s u.external 15 (pcAt (nameOffset cmd.tool)) ∧
      Cell s u.external 14 (idPtr k) ∧ gpr u 15 = idPtr k+1 := by
  rcases callHeader h state ro tools action entry index src ptr len with
    ⟨no,fail⟩ | ⟨a,k,rest,yes,ha,rec,save,idx,pos,n⟩
  · exact .inl ⟨badHead no _,fail⟩
  rw [eat_iff.mp yes] at n
  obtain ⟨b,hb,v,slot,size,data⟩ := selectId ha.toProtectedGuarded
    (ha.chunk (src.cast (eat_iff.mp yes))) idx pos n
  rcases quoteId hb.toProtectedGuarded state ro v (hb.identity rec) size data with
    ⟨no,fail⟩ | ⟨u,tail,q,hu,v',out⟩
  · exact .inl ⟨badRest yes no,fail⟩
  have next := hb.afterFlow hu
  refine .inr ⟨u,k,tail,eatJoin yes q,ha.chain next,?_,next.identity rec,next.cell save,hu.cell slot,out⟩
  rw [idField,List.length_append,bump_add]; exact v'

theorem callNameField (h : ProtectedGuarded .send code s t 0x25a7) (state : History.State)
    (ro : Constants s.external) (src : View t.external (cur s) x xs)
    (label : Cell s t.external 15 (pcAt (nameOffset tool))) :
    (eat xs (nameField tool) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (nameField tool) = some tail ∧ Block s t u 0x264a [13] ∧
      View u.external (cur s) (bump x (nameField tool).length) tail ∧
      Cell s u.external 13 (gpr t 15) := by
  rcases test25a7 h state ro src with ⟨no,fail⟩ | ⟨a,rest,yes,ha,ptr,len,eq⟩
  · exact .inl ⟨badHead (badHead no _) _,fail⟩
  rw [eat_iff.mp yes] at len
  obtain ⟨b,hb,cell,n,p,l,size⟩ := nameLength ha.toProtectedGuarded ro (ha.cell label) len
  have left := ha.block.chain hb
  have chunk := left.chunk ((fromView src).drop (eat_iff.mp yes))
  rcases checkName hb.toProtectedGuarded state ro (x := x) chunk (p.trans ptr) n l size with
    ⟨no,fail⟩ | ⟨c,more,name,hc,ptr',len'⟩
  · exact .inl ⟨badHead (badRest yes no) _,fail⟩
  have q := hc.chunk (chunk.drop (eat_iff.mp name))
  have seen := eatJoin yes name
  rcases test2611 hc.toProtectedGuarded state ro q ptr' len' with ⟨no,fail⟩ | ⟨d,last,ok,hd,pos,m⟩
  · exact .inl ⟨badRest seen no,fail⟩
  rw [eat_iff.mp ok] at m
  obtain ⟨u,hu,v,_,_⟩ := advance263a hd.toProtectedGuarded
    (hd.chunk (q.cast (eat_iff.mp ok))) rfl pos m
  have right := (hc.join hd).join hu
  refine .inr ⟨u,last,eatJoin seen ok,left.afterFlow right,?_,right.cell (eq ▸ cell)⟩
  rw [nameField,List.length_append,List.length_append,bump_add,bump_add]; exact v

theorem callArgsField [Helpers] (h : ProtectedGuarded .send code s t 0x264a) (state : History.State)
    (ro : Constants s.external) (src : View t.external (cur s) x xs)
    (store : Stored s t.external i body) :
    (eat xs (argField body) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (argField body) = some tail ∧ Flow s t u 0x2692 ∧
      gpr u 12 + 1 = bump x (argField body).length ∧ dword u 15 = word32 (brace ++ tail).length ∧
      Chunk u.external (gpr u 12) (brace ++ tail) := by
  rcases quote264a h state ro src store with ⟨no,fail⟩ | ⟨a,rest,yes,ha,v⟩
  · exact .inl ⟨badHead no _,fail⟩
  rcases test2665 ha.toProtectedGuarded state ro v with ⟨no,fail⟩ | ⟨u,tail,ok,hu,p,n⟩
  · exact .inl ⟨badRest yes no,fail⟩
  refine .inr ⟨u,tail,eatJoin yes ok,ha.join hu,?_,?_,?_⟩
  · rw [p,argField,List.length_append,bump_add]; rfl
  · rw [← eat_iff.mp ok]; exact n
  rw [p]; exact hu.chunk ((fromView v).cast (eat_iff.mp ok))

theorem callObject [Helpers] (h : ProtectedGuarded .send code s t 0x2524) (state : History.State)
    (ro : Constants s.external) (tools : Tools s.external) (action : Action t.external i (.call cmd))
    (store : Stored s t.external i cmd.args)
    (entry : gpr t 1 = actionPtr i + 12) (index : gpr t 0 = word cmd.tool.tag.toNat)
    (src : Chunk t.external x xs) (ptr : gpr t 13 = x) (len : dword t 15 = word32 xs.length) :
    (eat xs (callLead cmd) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u k tail, eat xs (callLead cmd) = some tail ∧ Block s t u 0x2692 [15,14,13] ∧
      Identity u.external k cmd.id ∧ Cell s u.external 14 (idPtr k) ∧
      Cell s u.external 13 (idPtr k+1) ∧ gpr u 12 + 1 = bump x (callLead cmd).length ∧
      dword u 15 = word32 (brace ++ tail).length ∧ Chunk u.external (gpr u 12) (brace ++ tail) := by
  rw [leadFields]
  rcases callIdField h state ro tools action entry index src ptr len with
    ⟨no,fail⟩ | ⟨a,k,rest,yes,ha,v,rec,label,size,data⟩
  · exact .inl ⟨badHead (badHead no _) _,fail⟩
  rcases callNameField ha.toProtectedGuarded state ro v label with ⟨no,fail⟩ | ⟨b,more,name,hb,v',saved⟩
  · exact .inl ⟨badHead (badRest yes no) _,fail⟩
  have seen := eatJoin yes name
  rcases callArgsField hb.toProtectedGuarded state ro v' ((ha.chain hb).payload store) with
    ⟨no,fail⟩ | ⟨u,last,args,hu,p,n,q⟩
  · exact .inl ⟨badRest seen no,fail⟩
  have end_ := hb.afterFlow hu
  rw [data] at saved
  refine .inr ⟨u,k,last,eatJoin seen args,ha.chain end_,end_.identity rec,
    end_.cell size,hu.cell saved,?_,n,q⟩
  rw [List.length_append,List.length_append,bump_add,bump_add]; exact p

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

variable [StackModel σ] [Separate σ]

theorem resultHead (h : ProtectedGuarded .send code s t 0x2692) (state : History.State)
    (ro : Constants s.external) (src : Chunk t.external (gpr t 12) (brace ++ xs))
    (len : dword t 15 = word32 (brace ++ xs).length) :
    (eat xs resultKey = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs resultKey = some tail ∧ Block s t u 0x26ce [9] ∧
      Cell s u.external 9 (gpr t 12+1) ∧
      View u.external (cur s) (bump (gpr t 12+1) resultKey.length) tail := by
  obtain ⟨a,pa,ga,fa⟩ := at2692 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at2696 pa
  rw [fa,len,natWord32 src.small,List.length_append,show brace.length = 1 by decide] at pb
  have hb := (beginFlow h).sameRegs pb (gb.trans ga)
  by_cases lt : 1+xs.length < 43
  · simp only [lt,decide_true,ite_true] at hb
    exact .inl ⟨short (by change xs.length < 42; omega),reject hb.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hb
  obtain ⟨c,pc,gc⟩ := at269c (PrivateCursor.start hb.toSite)
  obtain ⟨d,pd,gd⟩ := at26a1 pc
  have hd := hb.step pd (by rw [gd,gc]; rfl) (by rw [gd,gc]; rfl)
    (by rw [gd,gc]; rfl) (by rw [gd,gc]; rfl)
  have first : gpr d 7 = gpr t 12 + 1 := by rw [gd,gc,gb,ga]; rfl
  obtain ⟨e,w⟩ := at26a6 hd.toSite (by rw [addr9 hd.toWork]; exact slotWrite hd.toWork 9)
  rw [addr9 hd.toWork,first] at w
  obtain ⟨he,saved⟩ := putCell hd.toProtectedGuarded 9 w
  obtain ⟨f,pf,gf⟩ := at26aa (PrivateCursor.start he.toSite)
  have hf := (beginFlow he.toProtectedGuarded).step pf (by rw [gf]; rfl) (by rw [gf]; rfl)
    (by rw [gf]; rfl) (by rw [gf]; rfl)
  have srcPtr : gpr f 7 = gpr t 12+1 := by rw [gf,w.regs]; exact first
  obtain ⟨g,_,call,ok⟩ := literalCall (pat := resultKey) hf.toProtectedGuarded (at26b1 hf.toSite) ro (xs := xs)
    (by rw [srcPtr]; exact (hf.chunk (he.chunk (hd.chunk src.rest))).static)
    recordImage.2.2.2.2.2.2.1 (by rw [gf]; rfl) (by change 42 ≤ xs.length; omega)
    (by rw [gf,w.regs,gd]; rfl)
  have hg := hf.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at26b6 (PrivateCursor.start hg.toSite)
  obtain ⟨l,pl,gl⟩ := at26b8 pj
  rw [fj,ok] at pl
  have hl := hg.sameRegs pl (gl.trans gj)
  by_cases eq : xs.take resultKey.length = resultKey
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hl
    exact .inl ⟨eatNone eq,reject hl.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hl
  have q := (hd.block.chain he).afterFlow hl
  have split := eat_iff.mp (eatSome eq)
  have parts := q.chunk (src.cast (show brace ++ xs = (brace ++ resultKey) ++ xs.drop resultKey.length from
    (congrArg (brace ++ ·) split).trans (List.append_assoc ..).symm))
  have size : dword l 15 = word32 (brace ++ xs).length := by
    rw [dword,gl,gj,call.saved 15 (by decide),gf,w.regs,gd,gc,gb,ga]; exact len
  rw [show brace ++ xs = (brace ++ resultKey) ++ xs.drop resultKey.length from
    (congrArg (brace ++ ·) split).trans (List.append_assoc ..).symm] at size
  obtain ⟨u,hu,v,_,_⟩ := advance26be hl.toProtectedGuarded parts rfl
    (by rw [gl,gj,call.saved 12 (by decide),gf,w.regs,gd,gc,gb,ga]; rfl) size
  refine .inr ⟨u,_,eatSome eq,q.afterFlow hu,(hl.join hu).cell saved,?_⟩
  rw [List.length_append,bump_add] at v
  exact v

theorem outputHeader [Helpers] (h : ProtectedGuarded .send code s t 0x2692) (state : History.State)
    (ro : Constants s.external) (src : Chunk t.external (gpr t 12) (brace ++ xs))
    (len : dword t 15 = word32 (brace ++ xs).length)
    (rec : Identity t.external k id) (size : Cell s t.external 14 (idPtr k))
    (data : Cell s t.external 13 (idPtr k+1)) :
    (eat xs (outputLead id) = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (outputLead id) = some tail ∧ Block s t u 0x2728 [9] ∧
      Cell s u.external 9 (gpr t 12+1) ∧
      View u.external (cur s) (bump (gpr t 12+1) (outputLead id).length) tail := by
  rcases resultHead h state ro src len with ⟨no,fail⟩ | ⟨a,rest,yes,ha,slot,v⟩
  · exact .inl ⟨badHead (badHead no _) _,fail⟩
  rcases quote26ce ha.toProtectedGuarded state ro v (ha.identity rec) (ha.cell size) (ha.cell data) with
    ⟨no,fail⟩ | ⟨b,more,q,hb,v'⟩
  · exact .inl ⟨badHead (badRest yes no) _,fail⟩
  have seen := eatJoin yes q
  rcases test26ea hb.toProtectedGuarded state ro v' with ⟨no,fail⟩ | ⟨c,last,ok,hc,p,n⟩
  · exact .inl ⟨badRest seen no,fail⟩
  rw [eat_iff.mp ok] at n
  obtain ⟨u,hu,view,_,_⟩ := advance2718 hc.toProtectedGuarded
    (hc.chunk ((fromView v').cast (eat_iff.mp ok))) rfl p n
  have right := (hb.join hc).join hu
  refine .inr ⟨u,last,eatJoin seen ok,ha.afterFlow right,right.cell slot,?_⟩
  rw [outputLead,List.length_append,List.length_append,bump_add,bump_add]
  exact view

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

variable [StackModel σ] [Separate σ]

theorem resultField [Helpers] (h : ProtectedGuarded .send code s t 0x2728) (state : History.State)
    (ro : Constants s.external) (v : View t.external (cur s) x xs) :
    (field resultMax true xs = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u out tail, field resultMax true xs = some (out,tail) ∧ Flow s t u 0x2743 ∧
      View u.external (cur s) (bump x (quoted out).length) tail := by
  obtain ⟨a,pa,ga⟩ := at2728 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at272c pa
  obtain ⟨c,pc,gc⟩ := at2731 pb
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,done⟩ := callField (allow := true) (n := resultMax) hc.toProtectedGuarded
    (at2736 hc.toSite) ro (pc.mem.symm ▸ v) (by rw [gc,gb,ga]; exact curAddr h.toWork)
    (by rw [dword,gc,gb]; rfl) (by decide)
    (by rw [dword,gc]; change (1 : BitVec 32) ≠ 0 ↔ true = true; decide)
  have hd := hc.parse done
  obtain ⟨e,pe,ge,fe⟩ := at273b (PrivateCursor.start hd.toSite)
  obtain ⟨u,pu,gu⟩ := at273d pe
  rw [fe,dword,done.result] at pu
  have hu := hd.sameRegs pu (gu.trans ge)
  cases eq : field resultMax true xs with
  | none =>
    rw [eq] at hu
    exact .inl ⟨rfl,reject hu.toProtectedGuarded⟩
  | some pair =>
    obtain ⟨out,tail⟩ := pair
    rw [eq] at hu
    refine .inr ⟨u,out,tail,rfl,hu,?_⟩
    rw [pu.mem]
    have rem := done.view
    rw [eq] at rem
    exact hd.tailView rem (field_spec eq).1 v

theorem callMatch [Helpers] (h : ProtectedGuarded .send code s t 0x2524) (state : History.State)
    (ro : Constants s.external) (tools : Tools s.external) (action : Action t.external i (.call cmd))
    (store : Stored s t.external i cmd.args)
    (entry : gpr t 1 = actionPtr i + 12) (index : gpr t 0 = word cmd.tool.tag.toNat)
    (src : Chunk t.external x xs) (ptr : gpr t 13 = x) (len : dword t 15 = word32 xs.length) :
    (matchOne (.call cmd) xs = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u r tail p, matchOne (.call cmd) xs = some (r,tail) ∧
      Block s t u 0x277e [15,14,13,9] ∧ xs = r.json ++ tail ∧ Cell s u.external 9 p ∧
      Chunk u.external p (addition r) ∧ gpr u 13 = bump p (addition r).length ∧
      gpr u 13 = bump x r.json.length ∧ dword u 15 = word32 tail.length := by
  rcases callObject h state ro tools action store entry index src ptr len with
    ⟨no,fail⟩ | ⟨a,k,rest,yes,ha,rec,size,data,pos,n,chunk⟩
  · refine .inl ⟨?_,fail⟩
    rw [matchOne,badHead no]; rfl
  rcases outputHeader ha.toProtectedGuarded state ro chunk n rec size data with
    ⟨no,fail⟩ | ⟨b,more,key,hb,slot,v⟩
  · refine .inl ⟨?_,fail⟩
    rw [matchOne,badRest yes no]; rfl
  have seen := eatJoin yes key
  rcases resultField hb.toProtectedGuarded state ro v with ⟨no,fail⟩ | ⟨c,out,end_,fieldOk,hc,v'⟩
  · refine .inl ⟨?_,fail⟩
    simp only [matchOne,seen,Bind.bind,Option.bind,no]
  rcases test2743 hc.toProtectedGuarded state ro v' with ⟨no,fail⟩ | ⟨d,last,ok,hd,p,m⟩
  · refine .inl ⟨?_,fail⟩
    change eat end_ (literal "}") = none at no
    simp only [matchOne,seen,Bind.bind,Option.bind,fieldOk,no]
  rw [eat_iff.mp ok] at m
  obtain ⟨u,hu,_,addr,rem⟩ := advance2770 hd.toProtectedGuarded
    (hd.chunk ((fromView v').cast (eat_iff.mp ok))) rfl p m
  have scan := (hc.join hd).join hu
  have go := (ha.chain hb).afterFlow scan
  let r := Record.call cmd ⟨0x80,out⟩
  have eq : r.json = callLead cmd ++ addition r := callJson _ _
  have result : rest = addition r ++ last := by
    change rest = (outputLead cmd.id ++ quoted out ++ brace) ++ last
    rw [eat_iff.mp key,(field_spec fieldOk).1,eat_iff.mp ok,List.append_assoc,List.append_assoc]
  have toEnd : gpr u 13 = bump (gpr a 12+1) (addition r).length := by
    change gpr u 13 = bump (gpr a 12+1) (outputLead cmd.id ++ quoted out ++ brace).length
    rw [List.length_append,List.length_append,bump_add,bump_add]; exact addr
  refine .inr ⟨u,r,last,gpr a 12+1,?_,go,?_,scan.cell slot,?_,toEnd,?_,rem⟩
  · change eat end_ (literal "}") = some last at ok
    simp only [matchOne,seen,Bind.bind,Option.bind,fieldOk,ok]; rfl
  · rw [eq,eat_iff.mp yes,result,List.append_assoc]
  · exact (hb.afterFlow scan).chunk (chunk.rest.cast result).head
  rw [eq,List.length_append,bump_add,toEnd,pos]

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
