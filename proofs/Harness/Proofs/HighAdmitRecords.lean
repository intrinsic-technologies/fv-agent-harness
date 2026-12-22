import Harness.Proofs.HighAdmitChunks
import Harness.Proofs.HighAdmitSuffix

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

theorem test2488 (h : ProtectedGuarded .send code s t 0x2488) (state : History.State)
    (ro : Constants s.external) (v : Chunk t.external x xs)
    (ptr : gpr t 13 = x) (len : dword t 15 = word32 xs.length) :
    (eat xs messageKey = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs messageKey = some tail ∧ Flow s t u 0x24ae ∧
      gpr u 13 = x ∧ dword u 15 = word32 xs.length ∧ gpr u 12 = gpr t 12 := by
  obtain ⟨b,pb,gb,fb⟩ := at2488 (PrivateCursor.start h.toSite)
  obtain ⟨c,pc,gc⟩ := at248c pb
  rw [fb,len,natWord32 v.small] at pc
  have hc := (beginFlow h).step pc (by rw [gc,gb]) (by rw [gc,gb])
    (by rw [gc,gb]) (by rw [gc,gb])
  by_cases lt : xs.length < 78
  · simp only [lt,decide_true,ite_true] at hc
    exact .inl ⟨short lt,reject hc.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hc
  obtain ⟨e,pe,ge⟩ := at2492 (PrivateCursor.start hc.toSite)
  obtain ⟨f,pf,gf⟩ := at2497 pe
  obtain ⟨g,pg,gg⟩ := at249a pf
  have hg := hc.step pg (by rw [gg,gf,ge]; rfl) (by rw [gg,gf,ge]; rfl)
    (by rw [gg,gf,ge]; rfl) (by rw [gg,gf,ge]; rfl)
  have src : gpr g 7 = x := by rw [gg,gf,ge,gc,gb]; exact ptr
  obtain ⟨i,_,call,ok⟩ := literalCall (pat := messageKey) hg.toProtectedGuarded (at24a1 hg.toSite) ro (xs := xs)
    (by rw [src,pg.mem,pc.mem]; exact v.static) recordImage.2.2.1 (by rw [gg]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gg,gf,ge]; rfl)
  have hi := hg.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at24a6 (PrivateCursor.start hi.toSite)
  obtain ⟨u,pu,gu⟩ := at24a8 pj
  rw [fj,ok] at pu
  have hu := hi.sameRegs pu (gu.trans gj)
  by_cases eq : xs.take messageKey.length = messageKey
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_,?_⟩
  · rw [gu,gj,call.saved 13 (by decide),gg,gf,ge,gc,gb]; exact ptr
  · rw [dword,gu,gj,call.saved 15 (by decide),gg,gf,ge,gc,gb]; exact len
  · rw [gu,gj,call.saved 12 (by decide),gg,gf,ge,gc,gb]; rfl

theorem test25a7 (h : ProtectedGuarded .send code s t 0x25a7) (state : History.State)
    (ro : Constants s.external) (v : View t.external (cur s) x xs) :
    (eat xs nameKey = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs nameKey = some tail ∧ Flow s t u 0x25d5 ∧
      gpr u 13 = x ∧ dword u 12 = word32 xs.length ∧ gpr u 15 = gpr t 15 := by
  obtain ⟨a,pa,ga⟩ := at25a7 (PrivateCursor.start h.toSite) (readRem h.toWork)
  have len : dword a 12 = word32 xs.length := by
    rw [dword,ga,remAddr h.toWork,v.len]; exact low32 _
  obtain ⟨b,pb,gb,fb⟩ := at25ab pa
  obtain ⟨c,pc,gc⟩ := at25af pb
  rw [fb,len,natWord32 v.small] at pc
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  by_cases lt : xs.length < 9
  · simp only [lt,decide_true,ite_true] at hc
    exact .inl ⟨short lt,reject hc.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hc
  obtain ⟨d,pd,gd⟩ := at25b5 (PrivateCursor.start hc.toSite) (readCur hc.toWork)
  obtain ⟨e,pe,ge⟩ := at25b9 pd
  obtain ⟨f,pf,gf⟩ := at25be pe
  obtain ⟨g,pg,gg⟩ := at25c1 pf
  have hg := hc.step pg (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
    (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
  have src : gpr g 7 = x := by rw [gg,gf,ge,gd,curAddr hc.toWork,pc.mem,v.ptr]; rfl
  obtain ⟨i,_,call,ok⟩ := literalCall (pat := nameKey) hg.toProtectedGuarded (at25c8 hg.toSite) ro (xs := xs)
    (by rw [src,pg.mem,pc.mem]; exact v.static) recordImage.2.2.2.2.1 (by rw [gg]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gg,gf,ge]; rfl)
  have hi := hg.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at25cd (PrivateCursor.start hi.toSite)
  obtain ⟨u,pu,gu⟩ := at25cf pj
  rw [fj,ok] at pu
  have hu := hi.sameRegs pu (gu.trans gj)
  by_cases eq : xs.take nameKey.length = nameKey
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_,?_⟩
  · rw [gu,gj,call.saved 13 (by decide),gg,gf,ge,gd,curAddr hc.toWork,pc.mem,v.ptr]; rfl
  · rw [dword,gu,gj,call.saved 12 (by decide),gg,gf,ge,gd,gc,gb]; exact len
  · rw [gu,gj,call.saved 15 (by decide),gg,gf,ge,gd,gc,gb,ga]; rfl

theorem test2611 (h : ProtectedGuarded .send code s t 0x2611) (state : History.State)
    (ro : Constants s.external) (v : Chunk t.external x xs)
    (ptr : gpr t 13 + gpr t 15 = x) (len : dword t 12 = word32 xs.length) :
    (eat xs argsKey = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs argsKey = some tail ∧ Flow s t u 0x263a ∧
      gpr u 13 = x ∧ dword u 12 = word32 xs.length := by
  obtain ⟨b,pb,gb,fb⟩ := at2611 (PrivateCursor.start h.toSite)
  obtain ⟨c,pc,gc⟩ := at2615 pb
  rw [fb,len,natWord32 v.small] at pc
  have hc := (beginFlow h).step pc (by rw [gc,gb]) (by rw [gc,gb])
    (by rw [gc,gb]) (by rw [gc,gb])
  by_cases lt : xs.length < 14
  · simp only [lt,decide_true,ite_true] at hc
    exact .inl ⟨short lt,reject hc.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hc
  obtain ⟨d,pd,gd⟩ := at261b (PrivateCursor.start hc.toSite)
  obtain ⟨e,pe,ge⟩ := at261e pd
  obtain ⟨f,pf,gf⟩ := at2623 pe
  obtain ⟨g,pg,gg⟩ := at2626 pf
  have hg := hc.step pg (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
    (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
  have src : gpr g 7 = x := by rw [gg,gf,ge,gd,gc,gb]; exact ptr
  obtain ⟨i,_,call,ok⟩ := literalCall (pat := argsKey) hg.toProtectedGuarded (at262d hg.toSite) ro (xs := xs)
    (by rw [src,pg.mem,pc.mem]; exact v.static) recordImage.2.2.2.2.2.1 (by rw [gg]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gg,gf,ge]; rfl)
  have hi := hg.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at2632 (PrivateCursor.start hi.toSite)
  obtain ⟨u,pu,gu⟩ := at2634 pj
  rw [fj,ok] at pu
  have hu := hi.sameRegs pu (gu.trans gj)
  by_cases eq : xs.take argsKey.length = argsKey
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_⟩
  · rw [gu,gj,call.saved 13 (by decide),gg,gf,ge,gd,gc,gb]; exact ptr
  · rw [dword,gu,gj,call.saved 12 (by decide),gg,gf,ge,gd,gc,gb]; exact len

theorem test2665 (h : ProtectedGuarded .send code s t 0x2665) (state : History.State)
    (ro : Constants s.external) (v : View t.external (cur s) x xs) :
    (eat xs brace = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs brace = some tail ∧ Flow s t u 0x2692 ∧
      gpr u 12 = x ∧ dword u 15 = word32 xs.length := by
  obtain ⟨a,pa,ga⟩ := at2665 (PrivateCursor.start h.toSite) (readRem h.toWork)
  have len : dword a 15 = word32 xs.length := by
    rw [dword,ga,remAddr h.toWork,v.len]; exact low32 _
  obtain ⟨b,pb,gb,fb⟩ := at2669 pa
  obtain ⟨c,pc,gc⟩ := at266c pb
  rw [fb,len,zeroTest v.small] at pc
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  by_cases lt : xs.length < 1
  · simp only [lt,decide_true,ite_true] at hc
    exact .inl ⟨short lt,reject hc.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hc
  obtain ⟨d,pd,gd⟩ := at2672 (PrivateCursor.start hc.toSite) (readCur hc.toWork)
  obtain ⟨e,pe,ge⟩ := at2676 pd
  obtain ⟨f,pf,gf⟩ := at267b pe
  obtain ⟨g,pg,gg⟩ := at267e pf
  have hg := hc.step pg (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
    (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
  have src : gpr g 7 = x := by rw [gg,gf,ge,gd,curAddr hc.toWork,pc.mem,v.ptr]; rfl
  obtain ⟨i,_,call,ok⟩ := literalCall (pat := brace) hg.toProtectedGuarded (at2685 hg.toSite) ro (xs := xs)
    (by rw [src,pg.mem,pc.mem]; exact v.static) recordImage.1 (by rw [gg]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gg,gf,ge]; rfl)
  have hi := hg.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at268a (PrivateCursor.start hi.toSite)
  obtain ⟨u,pu,gu⟩ := at268c pj
  rw [fj,ok] at pu
  have hu := hi.sameRegs pu (gu.trans gj)
  by_cases eq : xs.take brace.length = brace
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_⟩
  · rw [gu,gj,call.saved 12 (by decide),gg,gf,ge,gd,curAddr hc.toWork,pc.mem,v.ptr]; rfl
  · rw [dword,gu,gj,call.saved 15 (by decide),gg,gf,ge,gd,gc,gb]; exact len

theorem test26ea (h : ProtectedGuarded .send code s t 0x26ea) (state : History.State)
    (ro : Constants s.external) (v : View t.external (cur s) x xs) :
    (eat xs outputKey = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs outputKey = some tail ∧ Flow s t u 0x2718 ∧
      gpr u 12 = x ∧ dword u 15 = word32 xs.length := by
  obtain ⟨a,pa,ga⟩ := at26ea (PrivateCursor.start h.toSite) (readRem h.toWork)
  have len : dword a 15 = word32 xs.length := by
    rw [dword,ga,remAddr h.toWork,v.len]; exact low32 _
  obtain ⟨b,pb,gb,fb⟩ := at26ee pa
  obtain ⟨c,pc,gc⟩ := at26f2 pb
  rw [fb,len,natWord32 v.small] at pc
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  by_cases lt : xs.length < 10
  · simp only [lt,decide_true,ite_true] at hc
    exact .inl ⟨short lt,reject hc.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hc
  obtain ⟨d,pd,gd⟩ := at26f8 (PrivateCursor.start hc.toSite) (readCur hc.toWork)
  obtain ⟨e,pe,ge⟩ := at26fc pd
  obtain ⟨f,pf,gf⟩ := at2701 pe
  obtain ⟨g,pg,gg⟩ := at2704 pf
  have hg := hc.step pg (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
    (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
  have src : gpr g 7 = x := by rw [gg,gf,ge,gd,curAddr hc.toWork,pc.mem,v.ptr]; rfl
  obtain ⟨i,_,call,ok⟩ := literalCall (pat := outputKey) hg.toProtectedGuarded (at270b hg.toSite) ro (xs := xs)
    (by rw [src,pg.mem,pc.mem]; exact v.static) recordImage.2.2.2.2.2.2.2 (by rw [gg]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gg,gf,ge]; rfl)
  have hi := hg.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at2710 (PrivateCursor.start hi.toSite)
  obtain ⟨u,pu,gu⟩ := at2712 pj
  rw [fj,ok] at pu
  have hu := hi.sameRegs pu (gu.trans gj)
  by_cases eq : xs.take outputKey.length = outputKey
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_⟩
  · rw [gu,gj,call.saved 12 (by decide),gg,gf,ge,gd,curAddr hc.toWork,pc.mem,v.ptr]; rfl
  · rw [dword,gu,gj,call.saved 15 (by decide),gg,gf,ge,gd,gc,gb]; exact len

theorem test2743 (h : ProtectedGuarded .send code s t 0x2743) (state : History.State)
    (ro : Constants s.external) (v : View t.external (cur s) x xs) :
    (eat xs brace = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u tail, eat xs brace = some tail ∧ Flow s t u 0x2770 ∧
      gpr u 13 = x ∧ dword u 15 = word32 xs.length := by
  obtain ⟨a,pa,ga⟩ := at2743 (PrivateCursor.start h.toSite) (readRem h.toWork)
  have len : dword a 15 = word32 xs.length := by
    rw [dword,ga,remAddr h.toWork,v.len]; exact low32 _
  obtain ⟨b,pb,gb,fb⟩ := at2747 pa
  obtain ⟨c,pc,gc⟩ := at274a pb
  rw [fb,len,zeroTest v.small] at pc
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  by_cases lt : xs.length < 1
  · simp only [lt,decide_true,ite_true] at hc
    exact .inl ⟨short lt,reject hc.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hc
  obtain ⟨d,pd,gd⟩ := at2750 (PrivateCursor.start hc.toSite) (readCur hc.toWork)
  obtain ⟨e,pe,ge⟩ := at2754 pd
  obtain ⟨f,pf,gf⟩ := at2759 pe
  obtain ⟨g,pg,gg⟩ := at275c pf
  have hg := hc.step pg (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
    (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
  have src : gpr g 7 = x := by rw [gg,gf,ge,gd,curAddr hc.toWork,pc.mem,v.ptr]; rfl
  obtain ⟨i,_,call,ok⟩ := literalCall (pat := brace) hg.toProtectedGuarded (at2763 hg.toSite) ro (xs := xs)
    (by rw [src,pg.mem,pc.mem]; exact v.static) recordImage.1 (by rw [gg]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gg,gf,ge]; rfl)
  have hi := hg.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at2768 (PrivateCursor.start hi.toSite)
  obtain ⟨u,pu,gu⟩ := at276a pj
  rw [fj,ok] at pu
  have hu := hi.sameRegs pu (gu.trans gj)
  by_cases eq : xs.take brace.length = brace
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_⟩
  · rw [gu,gj,call.saved 13 (by decide),gg,gf,ge,gd,curAddr hc.toWork,pc.mem,v.ptr]; rfl
  · rw [dword,gu,gj,call.saved 15 (by decide),gg,gf,ge,gd,gc,gb]; exact len

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
