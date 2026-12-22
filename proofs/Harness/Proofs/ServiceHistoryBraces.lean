import Harness.Proofs.ServiceHistoryFlow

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

variable {p : Word}

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem _root_.JobChannel.HTTPS.Agent.ServiceElf.History.Machine.View.static
    (v : View m x y bs) : Static m y bs := ⟨v.read,by have := v.query; omega⟩

variable [StackModel σ] [Separate σ]

theorem messageClose (h : Guarded .send code s t 0x24dc) (state : History.State)
    (ro : Constants s.external) (zero : gpr t 13 = 0) (v : View t.external (cur s) p xs) :
    (eat xs (literal "}]}") = none ∧ Returns .send s (close state)) ∨
    ∃ u tail, eat xs (literal "}]}") = some tail ∧ Flow s t u 0x250f ∧
      gpr u 12 = gpr t 12 ∧ gpr u 13 = p ∧ dword u 15 = word32 xs.length := by
  obtain ⟨a,pa,ga⟩ := at24dc h.toSite.start (readRem h.toWork)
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
    exact .inl ⟨short lt,rejectBoth hd.toGuarded (by rw [gd,gc,gb,ga]; exact zero)
      (by rw [gd,gc,gb]; rfl)⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hd
  obtain ⟨e,pe,ge⟩ := at24ef hd.toSite.start (readCur hd.toWork)
  obtain ⟨f,pf,gf⟩ := at24f3 pe
  obtain ⟨g,pg,gg⟩ := at24f8 pf
  obtain ⟨i,pi,gi⟩ := at24fb pg
  have hi := hd.step pi (by rw [gi,gg,gf,ge]; rfl) (by rw [gi,gg,gf,ge]; rfl)
    (by rw [gi,gg,gf,ge]; rfl) (by rw [gi,gg,gf,ge]; rfl)
  have ptr : gpr i 7 = p := by rw [gi,gg,gf,ge,curAddr hd.toWork,pd.mem,v.ptr]; rfl
  obtain ⟨j,_,call,ok⟩ := literalCall hi.toGuarded (at2502 hi.toSite) ro (xs := xs)
    (by rw [ptr,pi.mem,pd.mem]; exact v.static) recordImage.2.1 (by rw [gi,gg,gf]; rfl)
    (Nat.le_of_not_gt lt) (by rw [gi,gg,gf]; rfl)
  have hj := hi.libStep call
  obtain ⟨k,pk,gk,fk⟩ := at2507 hj.toSite.start
  obtain ⟨u,pu,gu⟩ := at2509 pk
  rw [fk,ok] at pu
  have hu := hj.sameRegs pu (gu.trans gk)
  by_cases eq : xs.take (literal "}]}").length = literal "}]}"
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_,?_⟩
  · rw [gu,gk,call.saved 12 (by decide),gi,gg,gf,ge,gd,gc,gb,ga]; rfl
  · rw [gu,gk,call.saved 13 (by decide),gi,gg,gf,ge,curAddr hd.toWork,pd.mem,v.ptr]; rfl
  rw [dword,gu,gk,call.saved 15 (by decide),gi,gg,gf,ge,gd,gc]; exact len

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
