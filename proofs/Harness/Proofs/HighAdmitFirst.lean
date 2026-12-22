import Harness.Proofs.HighAdmitEntry
import Harness.Proofs.HighAdmitSuffix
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

variable [StackModel σ] [Separate σ]

theorem initialHead (h : ProtectedGuarded .send code s t 0x27e0) (args : Entry .send s state bs)
    (fit : fits requestMax bs.length) (ptr : gpr t 12 = Routine.send.input)
    (len : gpr t 14 = word bs.length) :
    (eat bs firstBytes = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u xs, eat bs firstBytes = some xs ∧ Flow s t u 0x2805 ∧ gpr u 12 = Routine.send.input := by
  obtain ⟨a,pa,ga,fa⟩ := at27e0 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at27e7 pa
  rw [fa,dword,len,shrink,natWord32 args.size] at pb
  have hb := (beginFlow h).sameRegs pb (gb.trans ga)
  by_cases small : bs.length < 0x254
  · simp only [small,decide_true,ite_true] at hb
    exact .inl ⟨short (by rw [firstLength]; exact small),reject hb.toProtectedGuarded⟩
  simp only [small,decide_false,Bool.false_eq_true,ite_false] at hb
  obtain ⟨c,pc,gc⟩ := at27ed (PrivateCursor.start hb.toSite)
  obtain ⟨d,pd,gd⟩ := at27f4 pc
  obtain ⟨e,pe,ge⟩ := at27f9 pd
  have he := hb.step pe (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
    (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
  have base : gpr e 7 = Routine.send.input := by rw [ge,gd,gc,gb,ga]; exact ptr
  obtain ⟨f,_,call,ok⟩ := literalCall he.toProtectedGuarded (at27fc he.toSite) args.ro (xs := bs)
    (by rw [base]; exact input he.toWork args fit) firstImage (by rw [ge,gd,gc]; rfl)
    (by rw [firstLength]; omega) (by rw [ge,gd,firstLength]; rfl)
  have hf := he.libStep call
  obtain ⟨g,pg,gg,fg⟩ := at2801 (PrivateCursor.start hf.toSite)
  obtain ⟨u,pu,gu⟩ := at2803 pg
  rw [fg,ok] at pu
  have hu := hf.sameRegs pu (gu.trans gg)
  by_cases eq : bs.take firstBytes.length = firstBytes
  · simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
    refine .inr ⟨u,_,eatSome eq,hu,?_⟩
    rw [gu,gg,call.saved 12 (by decide),ge,gd,gc,gb,ga]; exact ptr
  simp only [eq,decide_false,Bool.not_false,ite_true] at hu
  exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩

omit [StackModel σ] in
theorem initialCursor (h : ProtectedGuarded .send code s t 0x2805)
    (ptr : gpr t 12 = Routine.send.input) (len : gpr t 14 = word (firstBytes ++ xs).length)
    (src : Static t.external Routine.send.input (firstBytes ++ xs))
    (sz : (firstBytes ++ xs).length ≤ 0x200000) :
    ∃ u, Flow s t u 0x281e ∧ gpr u 12 = Routine.send.input ∧ gpr u 7 = cur s ∧
      View u.external (cur s) (bump Routine.send.input firstBytes.length) xs := by
  obtain ⟨a,pa,ga⟩ := at2805 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at280d pa
  have hb := (beginFlow h).step pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
    (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have loc : gpr b 7 = cur s := by rw [gb,ga]; exact curAddr h.toWork
  have pos : gpr b 0 = bump Routine.send.input firstBytes.length := by
    rw [gb,ga,firstLength]; change gpr t 12 + 0x254 = _; rw [ptr]; rfl
  obtain ⟨c,w⟩ := at2811 hb.toSite (by rw [loc,wordZero]; exact writeCur hb.toWork)
  rw [loc,wordZero,pos] at w
  obtain ⟨hc,value⟩ := hb.putPtr w
  obtain ⟨d,pd,gd⟩ := at2814 (PrivateCursor.start hc.toSite)
  have hd := hc.step pd (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl)
  have here : gpr d 7 = cur s := by rw [gd,w.regs]; exact loc
  have size : dword d 0 = word32 xs.length := by
    rw [dword,gd,hc.r14,len,List.length_append,firstLength]
    change (((word (596 + xs.length) + -word 596).setWidth 32).setWidth 64).setWidth 32 = _
    rw [dropWide,shrink,low32]
  obtain ⟨u,v⟩ := at281b hd.toSite (by rw [here]; exact writeRem hd.toWork)
  rw [here,size] at v
  obtain ⟨hu,p,n⟩ := hd.putLen v (pd.mem.symm ▸ value)
  exact ⟨u,hu,by rw [v.regs,gd,w.regs,gb,ga]; exact ptr,by rw [v.regs,here],
    makeView hu.toWork (hu.source src) sz p n⟩

theorem taskField [Helpers] (h : ProtectedGuarded .send code s t 0x281e)
    (ro : Constants s.external) (ptr : gpr t 12 = Routine.send.input) (loc : gpr t 7 = cur s)
    (view : View t.external (cur s) (bump Routine.send.input firstBytes.length) xs)
    (state : History.State) :
    (field requestMax false xs = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u task tail, field requestMax false xs = some (task,tail) ∧ Flow s t u 0x2831 ∧
      gpr u 12 = Routine.send.input ∧ gpr u 13 = 0 ∧
      View u.external (cur s) (bump Routine.send.input (firstBytes ++ quoted task).length) tail := by
  obtain ⟨a,pa,ga⟩ := at281e (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at2821 pa
  obtain ⟨c,pc,gc⟩ := at2826 pb
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,done⟩ := callField (allow := false) (n := requestMax) hc.toProtectedGuarded
    (at2828 hc.toSite) ro (pc.mem.symm ▸ view) (by rw [gc,gb,ga]; exact loc)
    (by rw [dword,gc,gb]; rfl) (by decide)
    (by rw [dword,gc,BitVec.xor_self]; change (0 : BitVec 32) ≠ 0 ↔ false = true; decide)
  have hd := hc.parse done
  obtain ⟨e,pe,ge,fe⟩ := at282d (PrivateCursor.start hd.toSite)
  obtain ⟨u,pu,gu⟩ := at282f pe
  rw [fe,dword,done.result] at pu
  have hu := hd.sameRegs pu (gu.trans ge)
  have zero : gpr u 13 = 0 := by rw [gu,ge,done.call.saved 13 (by decide),gc,gb,ga,BitVec.xor_self]; rfl
  cases eq : field requestMax false xs with
  | none =>
    rw [eq] at hu
    exact .inl ⟨rfl,rejectPtr hu.toProtectedGuarded zero⟩
  | some pair =>
    obtain ⟨task,tail⟩ := pair
    rw [eq] at hu
    refine .inr ⟨u,task,tail,rfl,hu,?_,zero,?_⟩
    · rw [gu,ge,done.call.saved 12 (by decide),gc,gb,ga]; exact ptr
    rw [pu.mem,List.length_append,bump_add]
    have v := done.view
    rw [eq] at v
    exact hd.tailView v (field_spec eq).1 view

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
variable {p : Word}

variable [StackModel σ] [Separate σ]

theorem taskClose (h : ProtectedGuarded .send code s t 0x2831) (state : History.State)
    (ro : Constants s.external) (zero : gpr t 13 = 0) (v : View t.external (cur s) p xs) :
    (eat xs (literal "}]}") = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (literal "}]}") = some tail ∧ Flow s t u 0x285c ∧
      gpr u 12 = gpr t 12 ∧ gpr u 13 = p ∧ dword u 15 = word32 xs.length := by
  obtain ⟨a,pa,ga⟩ := at2831 (PrivateCursor.start h.toSite) (readRem h.toWork)
  obtain ⟨b,pb,gb⟩ := at2835 pa
  obtain ⟨c,pc,gc,fc⟩ := at283a pb
  obtain ⟨d,pd,gd⟩ := at283e pc
  have len : dword b 15 = word32 xs.length := by
    rw [dword,gb,ga,remAddr h.toWork,v.len]; exact low32 _
  rw [fc,len,natWord32 v.small] at pd
  have hd := (beginFlow h).step pd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  by_cases lt : xs.length < 3
  · simp only [lt,decide_true,ite_true] at hd
    exact .inl ⟨short lt,rejectBoth hd.toProtectedGuarded (by rw [gd,gc,gb,ga]; exact zero)
      (by rw [gd,gc,gb]; rfl)⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hd
  obtain ⟨e,pe,ge⟩ := at2840 (PrivateCursor.start hd.toSite) (readCur hd.toWork)
  obtain ⟨f,pf,gf⟩ := at2844 pe
  obtain ⟨g,pg,gg⟩ := at284b pf
  obtain ⟨i,pi,gi⟩ := at2850 pg
  have hi := hd.step pi (by rw [gi,gg,gf,ge]; rfl) (by rw [gi,gg,gf,ge]; rfl)
    (by rw [gi,gg,gf,ge]; rfl) (by rw [gi,gg,gf,ge]; rfl)
  have ptr : gpr i 7 = p := by rw [gi,gg,gf,ge,curAddr hd.toWork,pd.mem,v.ptr]; rfl
  obtain ⟨j,_,call,ok⟩ := literalCall hi.toProtectedGuarded (at2853 hi.toSite) ro (xs := xs)
    (by rw [ptr,pi.mem,pd.mem]; exact v.static) recordImage.2.1 (by rw [gi,gg,gf]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gi,gg,gf]; rfl)
  have hj := hi.libStep call
  obtain ⟨k,pk,gk,fk⟩ := at2858 (PrivateCursor.start hj.toSite)
  obtain ⟨u,pu,gu⟩ := at285a pk
  rw [fk,ok] at pu
  have hu := hj.sameRegs pu (gu.trans gk)
  by_cases eq : xs.take (literal "}]}").length = literal "}]}"
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_,?_⟩
  · rw [gu,gk,call.saved 12 (by decide),gi,gg,gf,ge,gd,gc,gb,ga]; rfl
  · rw [gu,gk,call.saved 13 (by decide),gi,gg,gf,ge,curAddr hd.toWork,pd.mem,v.ptr]; rfl
  rw [dword,gu,gk,call.saved 15 (by decide),gi,gg,gf,ge,gd,gc]; exact len

theorem messageClose (h : ProtectedGuarded .send code s t 0x24dc) (state : History.State)
    (ro : Constants s.external) (zero : gpr t 13 = 0) (v : View t.external (cur s) p xs) :
    (eat xs (literal "}]}") = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs (literal "}]}") = some tail ∧ Flow s t u 0x250f ∧
      gpr u 12 = gpr t 12 ∧ gpr u 13 = p ∧ dword u 15 = word32 xs.length := by
  obtain ⟨a,pa,ga⟩ := at24dc (PrivateCursor.start h.toSite) (readRem h.toWork)
  obtain ⟨b,pb,gb⟩ := at24e0 pa
  obtain ⟨c,pc,gc,fc⟩ := at24e5 pb
  obtain ⟨d,pd,gd⟩ := at24e9 pc
  have len : dword b 15 = word32 xs.length := by
    rw [dword,gb,ga,remAddr h.toWork,v.len]; exact low32 _
  rw [fc,len,natWord32 v.small] at pd
  have hd := (beginFlow h).step pd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
    (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  by_cases lt : xs.length < 3
  · simp only [lt,decide_true,ite_true] at hd
    exact .inl ⟨short lt,rejectBoth hd.toProtectedGuarded (by rw [gd,gc,gb,ga]; exact zero)
      (by rw [gd,gc,gb]; rfl)⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hd
  obtain ⟨e,pe,ge⟩ := at24ef (PrivateCursor.start hd.toSite) (readCur hd.toWork)
  obtain ⟨f,pf,gf⟩ := at24f3 pe
  obtain ⟨g,pg,gg⟩ := at24f8 pf
  obtain ⟨i,pi,gi⟩ := at24fb pg
  have hi := hd.step pi (by rw [gi,gg,gf,ge]; rfl) (by rw [gi,gg,gf,ge]; rfl)
    (by rw [gi,gg,gf,ge]; rfl) (by rw [gi,gg,gf,ge]; rfl)
  have ptr : gpr i 7 = p := by rw [gi,gg,gf,ge,curAddr hd.toWork,pd.mem,v.ptr]; rfl
  obtain ⟨j,_,call,ok⟩ := literalCall hi.toProtectedGuarded (at2502 hi.toSite) ro (xs := xs)
    (by rw [ptr,pi.mem,pd.mem]; exact v.static) recordImage.2.1 (by rw [gi,gg,gf]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gi,gg,gf]; rfl)
  have hj := hi.libStep call
  obtain ⟨k,pk,gk,fk⟩ := at2507 (PrivateCursor.start hj.toSite)
  obtain ⟨u,pu,gu⟩ := at2509 pk
  rw [fk,ok] at pu
  have hu := hj.sameRegs pu (gu.trans gk)
  by_cases eq : xs.take (literal "}]}").length = literal "}]}"
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_,?_⟩
  · rw [gu,gk,call.saved 12 (by decide),gi,gg,gf,ge,gd,gc,gb,ga]; rfl
  · rw [gu,gk,call.saved 13 (by decide),gi,gg,gf,ge,curAddr hd.toWork,pd.mem,v.ptr]; rfl
  rw [dword,gu,gk,call.saved 15 (by decide),gi,gg,gf,ge,gd,gc]; exact len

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

variable [StackModel σ] [Separate σ]

theorem initialEnd (h : ProtectedGuarded .send code s t 0x285c) (ro : Constants s.external)
    (fields : Fields t.external state)
    (src : Static t.external Routine.send.input (proj ++ literal "}]}" ++ tail))
    (small : (proj ++ literal "}]}" ++ tail).length ≤ 0x200000)
    (base : gpr t 12 = Routine.send.input)
    (len : gpr t 14 = word (proj ++ literal "}]}" ++ tail).length)
    (mode : dword t 3 = state.mode.word)
    (ptr : gpr t 13 = bump Routine.send.input proj.length)
    (rem : dword t 15 = word32 (literal "}]}" ++ tail).length) :
    ProtectedReturns .send s (suffixResult state (proj ++ literal "}]}") state.provider tail) := by
  obtain ⟨a,pa,ga⟩ := at285c (PrivateCursor.start h.toSite)
  obtain ⟨u,pu,gu⟩ := at2860 pa
  have hu := h.move pu (by rw [gu,ga]; rfl) (by rw [gu,ga]; rfl)
  refine suffix ⟨hu,?_,?_,fields.first,?_,small,?_,?_,?_,?_⟩ ro ?_
  · rw [pu.mem]; exact fields.seen
  · rw [pu.mem]; exact fields.hist
  · rw [pu.mem]; exact src
  · rw [gu,ga]; exact base
  · rw [dword,gu,ga]; exact mode
  · rw [gu,ga,ptr,List.length_append,bump_add]; rfl
  · have n : dword a 15 = word32 (literal "}]}" ++ tail).length := by rw [dword,ga]; exact rem
    rw [dword,gu,n,List.length_append]
    exact (low32 _).trans (dropLen 3 tail.length)
  rw [dword,gu,ga]
  change (gpr t 14).setWidth 32 = _
  rw [len,shrink]

theorem first [Helpers] (h : Dispatch s t state bs) (args : Entry .send s state bs)
    (mode : state.mode = .first) : ProtectedReturns .send s (check state bs) := by
  have entry := h.toProtectedGuarded
  rw [ite_eq_left mode] at entry
  rw [checkSplit _ _ h.valid,splitQuery,mode]
  rcases initialHead entry args h.valid.1 h.ptr h.len with ⟨no,fail⟩ | ⟨a,xs,yes,ha,base⟩
  · rw [no]; exact fail
  have eq := eat_iff.mp yes
  have src := input ha.toWork args h.valid.1
  have sz : bs.length ≤ 0x200000 := h.valid.1.2
  have len := ha.r14.trans h.len
  rw [eq] at src sz len
  obtain ⟨b,hb,ptr,loc,v⟩ := initialCursor ha.toProtectedGuarded base len src sz
  rcases taskField hb.toProtectedGuarded args.ro ptr loc v state with ⟨no,fail⟩ |
      ⟨c,task,rest,taskOk,hc,base',zero,v'⟩
  · simp only [yes,Bind.bind,Option.bind,no]; exact fail
  rcases taskClose hc.toProtectedGuarded state args.ro zero v' with ⟨no,fail⟩ |
      ⟨d,tail,endOk,hd,base'',endPtr,endSize⟩
  · simp only [yes,Bind.bind,Option.bind,taskOk,no]; exact fail
  have flow := ((ha.join hb).join hc).join hd
  have whole : bs = firstBytes ++ quoted task ++ literal "}]}" ++ tail := by
    rw [eq,(field_spec taskOk).1,eat_iff.mp endOk,List.append_assoc,List.append_assoc]
  have source := input hd.toWork args h.valid.1
  have small : bs.length ≤ 0x200000 := h.valid.1.2
  have count := flow.r14.trans h.len
  rw [whole] at source small count
  rw [eat_iff.mp endOk] at endSize
  have ok := initialEnd hd.toProtectedGuarded args.ro (flow.fields h.fields) source small
    (base''.trans base') count (by rw [dword,flow.rbx]; exact h.mode) endPtr endSize
  by_cases eqLast : tail = controllerEnd
  · simp only [suffixResult,nextProvider,mode,ite_true,eqLast] at ok
    simp only [yes,taskOk,endOk,Bind.bind,Option.bind,guard,eqLast,ite_true]
    exact ok
  simp only [suffixResult,ite_eq_right eqLast] at ok
  simp only [yes,taskOk,endOk,Bind.bind,Option.bind,guard,ite_eq_right eqLast]
  exact ok

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
